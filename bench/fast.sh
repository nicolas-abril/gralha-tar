#!/bin/sh
# Build in isolation so the proof configuration stays unchanged.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "${1##*/}" = tar-c-fast ]; then
  {
    echo "#define TAR_PAR_CRC 1"
    if [ "${TAR_HW_CRC:-0}" = 1 ]; then echo "#define TAR_HW_CRC 1"; fi
    if [ "${TAR_MATCH8:-0}" = 1 ]; then echo "#define TAR_MATCH8 1"; fi
    if [ "${TAR_COMPACT:-0}" = 1 ]; then echo "#define TAR_BATCH_CHUNKS 32"; fi
    cat tar.c
  } > "$work/driver.c"
else
  mkdir "$work/demo"
  libs=$(cd "$LIBS" && pwd)
  # Keep imports inside the temporary tree. Bend validates resolved path
  # components, so a symlink through a directory like "src.v1" can fail.
  for pkg in byte-words crc32 deflate gzip-frame posix-at u64 ustar; do
    dest="$work/bend2-libs/$pkg"
    mkdir -p "$dest"
    cp "$libs/$pkg"/*.bend "$dest/"
    if [ -d "$libs/$pkg/effs" ]; then cp -R "$libs/$pkg/effs" "$dest/"; fi
  done
  if [ "${TAR_MATCH8:-0}" = 1 ]; then
    patch -s -f -F 0 "$work/bend2-libs/deflate/deflate.bend" < bench/match8.patch
  fi
  cp tar.bend core.bend fs.bend fsm.bend fst.bend hdr.bend "$work/demo/"
  sed '/^def enabled()/ {
    n
    s/False{}/True{}/
  }' parcrc.bend > "$work/demo/parcrc.bend"
  cmp -s parcrc.bend "$work/demo/parcrc.bend" && exit 1
  if [ "${TAR_HW_CRC:-0}" = 1 ]; then
    cp bench/armcrc.bend "$work/demo/"
    sed '/^import Base/a\
import ./armcrc.bend as Arm
      s/Crc32.fast(a, start, size, 0)/Arm.hw_crc(a, start, size)/
    ' "$work/demo/parcrc.bend" > "$work/arm.bend"
    grep -q 'Arm.hw_crc' "$work/arm.bend"
    mv "$work/arm.bend" "$work/demo/parcrc.bend"
  fi
  # 32 chunks plus the dictionary fit in an 8 MiB input array.
  if [ "${TAR_COMPACT:-0}" = 1 ]; then
    sed 's/pick(U32.is_gt(w, 15), 60,/pick(U32.is_gt(w, 8), 32,/' core.bend > "$work/demo/core.bend"
    cmp -s core.bend "$work/demo/core.bend" && exit 1
  fi
  # BEND may include a launcher and the path to main.ts.
  $BEND "$work/demo/tar.bend" -o "$work/driver.c"
fi
if [ "${TAR_PGO:-1}" = 0 ]; then
  clang -O3 "$work/driver.c" -o "$1" -pthread -lm
  exit
fi
if command -v llvm-profdata >/dev/null; then
  profdata=llvm-profdata
else
  profdata=$(xcrun --find llvm-profdata)
fi
clang -O3 -fprofile-instr-generate "$work/driver.c" -o "$work/train" -pthread -lm
(
  cd "$work"
  export TAR_C_THREADS=1 LLVM_PROFILE_FILE="$work/run-%p.profraw" BENDRTS="--threads 1"
  # Exercise several chunks even with the smaller C twin.
  for i in 1 2 3 4 5 6 7 8; do cat driver.c; done > training
  for level in 1 6; do
    ./train "-cz${level}f" train.gz training
  done
  ./train -tzf train.gz >/dev/null
)
"$profdata" merge "$work"/*.profraw -o "$work/train.profdata"
clang -O3 -fprofile-instr-use="$work/train.profdata" "$work/driver.c" -o "$1" -pthread -lm

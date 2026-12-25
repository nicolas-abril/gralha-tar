BEND ?= bend
BINARY ?= tar
TWIN ?= tar-c
LIBS ?= ../bend2-libs
LIB_SRC = $(wildcard $(LIBS)/byte-words/*.bend $(LIBS)/byte-words/effs/* $(LIBS)/crc32/*.bend $(LIBS)/deflate/deflate.bend $(LIBS)/gzip-frame/gzip.bend $(LIBS)/gzip-frame/head.bend $(LIBS)/gzip-frame/drive.bend $(LIBS)/gzip-frame/reader.bend $(LIBS)/deflate/window.bend $(LIBS)/ustar/*.bend $(LIBS)/u64/u64.bend $(LIBS)/posix-at/at.bend $(LIBS)/posix-at/effs/*)

BEND_SRC = tar.bend core.bend parcrc.bend fs.bend fsm.bend fst.bend hdr.bend $(LIB_SRC)

all: $(BINARY)
both: $(BINARY) $(TWIN)

$(BINARY): $(BEND_SRC)
	$(BEND) tar.bend -o $(BINARY)

$(TWIN): tar.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -O2 -pthread tar.c -o $(TWIN)

tar-fast: $(BEND_SRC) bench/armcrc.bend bench/match8.patch
tar-c-fast: tar.c
tar-fast tar-c-fast: bench/fast.sh
	BEND="$(BEND)" LIBS="$(LIBS)" sh bench/fast.sh $@

twin-test: tar-c
	python3 tests/inflate.py ./tar-c
	python3 tests/cuts.py ./tar-c
	for suite in meta pax headers gzhead hostile stream integrity; do bash tests/$$suite.sh ./tar-c || exit 1; done

differential-test: tar tar-fast tar-c tar-c-fast
	python3 tests/twins.py ./tar ./tar-c
	python3 tests/twins.py ./tar-fast ./tar-c-fast

sanitizer-test: tar-fast
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	$(CC) -O1 -g -pthread -fsanitize=address,undefined -fno-sanitize-recover=all \
		-DTAR_PAR_CRC=1 tar.c -o "$$tmp/tar-c"; \
	python3 tests/twins.py ./tar-fast "$$tmp/tar-c"; \
	python3 tests/inflate.py "$$tmp/tar-c"

encoder-test: tar tar-fast tar-c tar-c-fast
	sh tests/encoder.sh

check: $(BINARY)
	$(BEND) core.bend --check-only

proofs:
	$(BEND) PROOF.bend

# Compare metadata with bsdtar. The C twin shares the encoder tests.
BSDTAR ?= bsdtar --no-mac-metadata --no-xattrs
smoke: $(BINARY)
	rm -rf smoke && mkdir smoke && printf 'hello tar\n' > smoke/a.txt && head -c 5000 /dev/urandom > smoke/b.bin
	cd smoke && TAR_ARGS="-cf out.tar a.txt b.bin" ../$(BINARY) && $(BSDTAR) -cf ref.tar a.txt b.bin && cmp out.tar ref.tar
	cd smoke && ../$(BINARY) -czf out.tgz a.txt b.bin && gzip -dc out.tgz | cmp - ref.tar
	cd smoke && TAR_ARGS="-czf - a.txt b.bin" ../$(BINARY) > stream.tgz && gzip -dc stream.tgz | cmp - ref.tar
	cd smoke && ../$(BINARY) -tzf out.tgz
	cd smoke && mkdir x && cd x && TAR_ARGS="-xzf ../out.tgz" ../../$(BINARY) && cmp a.txt ../a.txt && cmp b.bin ../b.bin
	rm -rf smoke

integrity: $(BINARY)
	sh tests/integrity.sh

clean:
	$(RM) $(BINARY) $(TWIN) tar-fast tar-c-fast
	rm -rf smoke

.PHONY: both twin-test differential-test sanitizer-test encoder-test all check proofs smoke integrity clean

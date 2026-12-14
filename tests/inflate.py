"""Exercise the C twin's DEFLATE block reader independently of the encoder."""
import binascii
from pathlib import Path
import struct
import subprocess
import sys

binary = Path(sys.argv[1]).resolve()


def member(body, decoded):
    return (bytes.fromhex("1f8b0800000000000003") + body +
            struct.pack("<II", binascii.crc32(decoded), len(decoded)))


def packed(bits):
    # Bits are given in wire order, least significant bit of each byte first.
    return int(bits[::-1], 2).to_bytes((len(bits) + 7) // 8, "little")


def check(data, valid):
    result = subprocess.run([binary, "-tzf", "-"], input=data,
                            capture_output=True, timeout=10)
    if result.returncode != (0 if valid else 1):
        raise SystemExit(f"unexpected exit {result.returncode}: {result.stderr!r}")


# A fixed-code literal zero, then a 258-byte overlapping match at distance
# one. Repeat far enough to refill the output window several times.
literal = "00110000"
match = "11000101" + "00000"
end = "0000000"
body = packed("110" + literal + match * 9000 + end)
valid = member(body, bytes(1 + 258 * 9000))
empty = member(bytes.fromhex("0300"), b"")
check(empty + valid + empty + valid, True)

# After an empty tar, the gzip trailer checks every decoded byte. A
# distance-four match copies whole words plus a two-byte tail, repeatedly
# crossing the output window while keeping the four distinct bytes in order.
seed = "".join(f"{48 + c:08b}" for c in b"abcd")
wide = packed("110" + literal * 512 + seed + "1100010100011" * 9000 + end)
check(member(wide, bytes(512) + b"abcd" * (1 + 258 * 9000 // 4)), True)

# Transition from a fixed block to a stored block. The prefix lookup
# may already have read the first byte of LEN when it finds the end code.
mixed = packed("010" + end + "100") + bytes.fromhex("0002fffd") + bytes(512)
check(member(mixed, bytes(512)) + valid, True)

# A new member must have its own empty dictionary, even if a backreference
# into the previous member would give bytes matching the trailer.
check(valid + member(packed("110" + match + end), bytes(258)), False)
for body in [
    packed("111"),                           # reserved block type
    bytes.fromhex("010000feff"),             # stored LEN and NLEN disagree
    packed("110" + "11000110" + end),         # reserved length 286
    packed("110" + "0000001" + "11110" + end),  # reserved distance 30
    packed("101" + "11111" + "0" * 24),      # too many literal codes
    packed("101" + "0" * 14 + "100" * 4),    # oversubscribed code tree
]:
    check(valid + member(body, b""), False)
print("DEFLATE boundary and malformed block tests passed")

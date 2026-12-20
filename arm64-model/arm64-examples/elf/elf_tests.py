#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""ELF64 loader acceptance/rejection tests for arm64-run."""
import os
import struct
import subprocess
import sys
import tempfile


def make_elf(code, machine=183, magic=b"\x7fELF", filesz=None, truncate=None):
    """Build a minimal ELF64 with one PT_LOAD at vaddr 0x400000, file offset 0x100."""
    ehdr = bytearray(64)
    ehdr[0:4] = magic
    ehdr[4] = 2  # ELFCLASS64
    ehdr[5] = 1  # little endian
    ehdr[6] = 1  # version
    struct.pack_into("<H", ehdr, 16, 2)      # ET_EXEC
    struct.pack_into("<H", ehdr, 18, machine)  # e_machine
    struct.pack_into("<I", ehdr, 20, 1)
    struct.pack_into("<Q", ehdr, 24, 0x400000)  # e_entry
    struct.pack_into("<Q", ehdr, 32, 64)     # e_phoff
    struct.pack_into("<H", ehdr, 52, 64)     # e_ehsize
    struct.pack_into("<H", ehdr, 54, 56)     # e_phentsize
    struct.pack_into("<H", ehdr, 56, 1)      # e_phnum
    phdr = bytearray(56)
    struct.pack_into("<I", phdr, 0, 1)       # PT_LOAD
    struct.pack_into("<I", phdr, 4, 5)       # R|X
    struct.pack_into("<Q", phdr, 8, 0x100)   # p_offset
    struct.pack_into("<Q", phdr, 16, 0x400000)  # p_vaddr
    struct.pack_into("<Q", phdr, 24, 0x400000)
    fsz = len(code) if filesz is None else filesz
    struct.pack_into("<Q", phdr, 32, fsz)
    struct.pack_into("<Q", phdr, 40, len(code))
    struct.pack_into("<Q", phdr, 48, 0x1000)
    blob = bytearray(0x100 + len(code))
    blob[:64] = ehdr
    blob[64:120] = phdr
    blob[0x100:] = code
    if truncate is not None:
        blob = blob[:truncate]
    return bytes(blob)



def make_elf_two_segments(code, data):
    """Two PT_LOAD segments: code at 0x400000 and data at 0x401000."""
    ehdr = bytearray(64)
    ehdr[0:4] = b"\x7fELF"
    ehdr[4] = 2
    ehdr[5] = 1
    ehdr[6] = 1
    struct.pack_into("<H", ehdr, 16, 2)
    struct.pack_into("<H", ehdr, 18, 183)
    struct.pack_into("<I", ehdr, 20, 1)
    struct.pack_into("<Q", ehdr, 24, 0x400000)
    struct.pack_into("<Q", ehdr, 32, 64)
    struct.pack_into("<H", ehdr, 52, 64)
    struct.pack_into("<H", ehdr, 54, 56)
    struct.pack_into("<H", ehdr, 56, 2)
    ph0 = bytearray(56)
    struct.pack_into("<II", ph0, 0, 1, 5)
    struct.pack_into("<QQQ", ph0, 8, 0x200, 0x400000, 0x400000)
    struct.pack_into("<QQQ", ph0, 32, len(code), len(code), 0x1000)
    ph1 = bytearray(56)
    struct.pack_into("<II", ph1, 0, 1, 6)
    struct.pack_into("<QQQ", ph1, 8, 0x300, 0x401000, 0x401000)
    struct.pack_into("<QQQ", ph1, 32, len(data), len(data), 0x1000)
    blob = bytearray(0x300 + len(data))
    blob[:64] = ehdr
    blob[64:120] = ph0
    blob[120:176] = ph1
    blob[0x200:0x200 + len(code)] = code
    blob[0x300:0x300 + len(data)] = data
    return bytes(blob)


def run(runner, blob):
    with tempfile.NamedTemporaryFile(delete=False) as f:
        f.write(blob)
        path = f.name
    try:
        p = subprocess.run([runner, path], capture_output=True)
        return p.returncode, p.stdout, p.stderr
    finally:
        os.unlink(path)


def main():
    runner = sys.argv[1]
    # movz x0, #42; movz x8, #94; svc #0  (exit_group(42)) little-endian words
    code = struct.pack("<III", 0xD2800540, 0xD2800BC8, 0xD4000001)
    checks = 0

    rc, out, err = run(runner, make_elf(code))
    assert rc == 42, f"valid ELF expected exit 42, got rc={rc} err={err!r}"
    checks += 1

    rc, out, err = run(runner, make_elf(code, magic=b"XXXX"))
    assert rc != 0, "bad magic should fail"
    checks += 1

    rc, out, err = run(runner, make_elf(code, machine=62))  # x86-64
    assert rc != 0, "wrong e_machine should fail"
    checks += 1

    rc, out, err = run(runner, make_elf(code, truncate=32))
    assert rc != 0, "truncated ELF should fail"
    checks += 1

    rc, out, err = run(runner, make_elf(code, filesz=0x1000))
    assert rc != 0, "out-of-bounds PT_LOAD should fail"
    checks += 1

    # Two PT_LOAD segments: code reads a 64-bit value from 0x401000 and exits with it (33).
    code2 = struct.pack(
        "<IIIII",
        0xD2820001,  # movz x1, #0x1000
        0xF2A00801,  # movk x1, #0x40, lsl #16  => x1 = 0x401000
        0xF9400020,  # ldr x0, [x1]
        0xD2800BC8,  # movz x8, #94
        0xD4000001,  # svc #0
    )
    data = struct.pack("<Q", 33)
    rc, out, err = run(runner, make_elf_two_segments(code2, data))
    assert rc == 33, f"two-segment ELF expected exit 33, got rc={rc} err={err!r}"
    checks += 1

    print(f"ok elf tests: {checks} cases")


if __name__ == "__main__":
    main()

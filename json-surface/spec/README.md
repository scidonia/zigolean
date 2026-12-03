# JSON surface specification

This directory pins the Zig surface required by the JSON kernel and the lexical
census that produces the pinned list. The subject is the kernel sources at one
Lean-LLVM revision, not Zig in general.

- Lean-LLVM revision: `beb66c7ed5d7a5254e42573ef23a3dff3fef350b`
- Kernel path: `kernel/json/zig/`

Files:

- `zig-surface-json.md` — the pinned inputs with line counts and SHA-256, the
  exact scan output, the counted and absent rows, the denotation rules, the
  row-set boundary, and the limits of the census.
- `README.md` — this file: how to reproduce the census.

The scan itself is the sibling script `json-surface/scan.sh`, one level up.

## Re-run

Extract the pinned kernel into a work directory, enter it, and run the scan from
this checkout. The scan takes exactly one directory argument and discovers the
`.zig` files underneath it.

```bash
mkdir -p <work-dir>
git -C <lean-llvm-checkout> archive beb66c7ed5d7a5254e42573ef23a3dff3fef350b kernel/json/zig \
  | tar -x -C <work-dir>
cd <work-dir>
bash <zigolean-checkout>/json-surface/scan.sh kernel/json/zig
```

Expected output shape: a `## files` section listing the discovered paths one per
line, a blank line, then `## constructs` followed by 47 rows of the form
`<token> <count>  <file:line>`, where a zero-count row prints `-` as its anchor.
On this pin the scan exits `0` with empty stderr and reproduces the block in
`zig-surface-json.md` byte for byte.

To check the script's behaviour rather than the pin's content, run the
companion self-check:

```bash
bash json-surface/spec/scan-contract.sh
```

The script is in this directory and is self-contained: it exercises the scan's
argument handling and discovery, comment and string stripping, token counting,
and output shape and anchors, and it exits 0 when the scan satisfies its checks.

No Zig toolchain is needed. The scan is a text census of source files: it strips
comments and literal contents and counts tokens, so it requires bash >= 4.4
(`mapfile -d`), GNU coreutils or BSD `sort -z`, `find`, `awk`, `mktemp`, and
`printf`.

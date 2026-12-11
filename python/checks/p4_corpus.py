#!/usr/bin/env python3
"""Generate the P4 distribution-validation corpus, deterministically.

The corpus reuses the P2 document set so the chosen A candidate is measured
on the same bytes: synthetic valid documents that distinguish construction
designs, policy refusals including failures late in a large document, and the
tracked differential and parser-proof corpora copied byte-for-byte.  Every
document is written under the output directory and a manifest records its size
and sha256, so the build, the clean-environment run and the evidence all read
identical bytes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]

REPO_GLOBS = [
    "Zigolean/ReleaseFast/Differential/corpus/*.json",
    "Zigolean/ParserProof/Consumer/corpus/*.json",
]


def _nested(depth: int) -> bytes:
    value = '"leaf"'
    for _ in range(depth):
        value = '{"k":[' + value + "]}"
    return value.encode()


def _flat_ints() -> bytes:
    return b"[" + b",".join(str(i).encode() for i in range(100_000)) + b"]"


def _wide_object() -> bytes:
    return b"{" + b",".join(b'"k%d":%d' % (i, i) for i in range(20_000)) + b"}"


def _string_heavy() -> bytes:
    return b"[" + b",".join(b'"s\\u00e9%d\\t\\n"' % i for i in range(20_000)) + b"]"


def _escaped_strings() -> bytes:
    item = b'"a\\"b\\\\c\\/d\\u00e9\\ud83d\\ude00\\u0000"'
    return b"[" + b",".join([item] * 12_000) + b"]"


def _repeated_keys() -> bytes:
    return b"{" + b",".join(b'"k%d":%d' % (i % 100, i) for i in range(20_000)) + b"}"


def _long_numbers() -> bytes:
    digits = (b"1234567890" * 300)[:3000]
    ints = [digits] * 200
    fraction = b"0." + b"1" * 300 + b"e-300"
    floats = [fraction] * 100
    return b"[" + b",".join(ints + floats) + b"]"


def _late(prefix_tail: bytes) -> bytes:
    return b"[" + b'"abcdefgh",' * 30_000 + prefix_tail


def corpus() -> list[tuple[str, str, bytes]]:
    entries: list[tuple[str, str, bytes]] = []
    entries += [
        ("flat-ints", "valid", _flat_ints()),
        ("wide-object", "valid", _wide_object()),
        ("string-heavy", "valid", _string_heavy()),
        ("escaped-strings", "valid", _escaped_strings()),
        ("repeated-keys", "valid", _repeated_keys()),
        ("long-numbers", "valid", _long_numbers()),
        ("negative-zero", "valid", b"[-0.0,0.0,-0,1e999,-1e999,1e-999]"),
        ("nested-arrays-1024", "valid", b"[" * 1024 + b"0" + b"]" * 1024),
        ("nested-objects", "valid", _nested(60)),
        ("late-trailing", "invalid", _late(b'"end"] x')),
        ("late-close", "invalid", _late(b'"end"}')),
        ("late-bad-escape", "invalid", _late(b'"bad\\q"]')),
        ("late-bad-number", "invalid", _late(b"01]")),
        ("late-noncharacter", "invalid", _late(b'"\\ufdd0"]')),
        ("late-trailing-comma", "invalid", _late(b'"end",]')),
        ("digit-limit", "construction-failure", b'{"a":[' + b"1" * 5000 + b"]}"),
        ("digit-limit-trailing", "invalid", b"[" + b"1" * 5000 + b"] x"),
        ("empty", "invalid", b""),
        ("bad-literal", "invalid", b"tru"),
        ("bad-number", "invalid", b"01"),
        ("control-character", "invalid", b'"a\x01b"'),
        ("lone-surrogate", "invalid", b'"\\ud834"'),
        ("raw-noncharacter", "invalid", '"\ufdd0"'.encode()),
        ("escaped-noncharacter", "invalid", b'"\\ufdd0"'),
        ("bad-utf8", "invalid", b'"\xff"'),
        ("byte-order-mark", "invalid", b"\xef\xbb\xbf{}"),
        ("depth-1025", "invalid", b"[" * 1025 + b"0" + b"]" * 1025),
        ("whitespace-only-large", "invalid", b" " * (1_048_576 + 1)),
    ]
    return entries


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    manifest = []
    for name, kind, data in corpus():
        path = out / f"{name}.json"
        path.write_bytes(data)
        manifest.append(
            {
                "name": name,
                "kind": kind,
                "file": path.name,
                "bytes": len(data),
                "sha256": hashlib.sha256(data).hexdigest(),
            }
        )

    for pattern in REPO_GLOBS:
        for source in sorted(REPO.glob(pattern)):
            data = source.read_bytes()
            label = source.parts[-3]  # Differential / Consumer
            name = "repo-" + label + "-" + source.stem
            path = out / f"{name}.json"
            path.write_bytes(data)
            manifest.append(
                {
                    "name": name,
                    "kind": "repo",
                    "file": path.name,
                    "bytes": len(data),
                    "sha256": hashlib.sha256(data).hexdigest(),
                    "source": str(source.relative_to(REPO)),
                }
            )

    (out / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf-8")
    total = sum(entry["bytes"] for entry in manifest)
    print(f"corpus: {len(manifest)} documents, {total} bytes, {out}")


if __name__ == "__main__":
    main()

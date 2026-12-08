#!/usr/bin/env python3
"""Count Lean proof bodies and find same-named duplicate theorem bodies.

Measurement rule (assessment §"What can already be measured"):
  body lines = nonblank, noncomment lines following the declaration's `:= by`,
  including a tactic on that same line if present.  The statement, doc comment
  and tests are excluded.

The parser is deliberately small: it reads top-level declarations (lines that
start at column zero with an optional modifier and `theorem`/`lemma`), splits
the declaration at the first `:= by`, and ends the body at the next top-level
declaration or section command.  Comments are Lean comments (`--` and nested
`/- ... -/`).

Usage:
  python3 count_lean_bodies.py FILE [FILE ...] [--json OUT] [--dup-scope A,B]

Output is one JSON document on stdout (or OUT):
  files: per-file declaration table with body line and token counts
  named_targets: the assessment's named targets
  duplicates: same-named theorem/lemma pairs across the given files whose
    normalized bodies match (comments, blank lines and per-line leading/trailing
    whitespace removed), and whose normalized headers also match
"""
from __future__ import annotations

import json
import re
import sys

DECL_RE = re.compile(
    r"^(?P<mods>(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*)"
    r"(?P<kind>theorem|lemma)\s+(?P<name>[^\s:({\[]+)"
)
OTHER_TOP_RE = re.compile(
    r"^(?:@\[|namespace\b|end\b|section\b|open\b|variable\b|set_option\b|"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:def|abbrev|instance|structure|inductive|class|axiom|opaque|example)\b)"
)

TARGETS = [
    ("Zigolean/Writer/PushRecProof.lean", "pushRec_correct"),
    ("Zigolean/Writer/PushRecProof.lean", "pushRec_total_correct"),
    ("Zigolean/ParserProof/Compiled/Entries.lean", "writeEntries_spec"),
    ("Zigolean/ParserProof/Compiled/Entries.lean", "writeSentinels_spec"),
    ("Zigolean/ParserProof/Compiled/Production.lean", "emitted_producer_consumer"),
    ("Zigolean/Theory/Source/PackNonzero.lean", "bodyRun_nonzero"),
    ("Zigolean/Theory/Source/PackNonzero.lean", "bodyRun_zero"),
    ("Zigolean/Theory/Source/PackNonzero.lean", "packNonzero_correct"),
]

# A Lean-ish lexical token.  Longest alternatives first: dotted identifiers,
# string/char literals, numeric literals, unicode identifiers, symbolic runs.
TOKEN_RE = re.compile(
    r'"(?:[^"\\]|\\.)*"'
    r"|'(?:[^'\\]|\\.)'"
    r"|0[xX][0-9a-fA-F_]+|0[bB][01_]+|[0-9][0-9_]*"
    r"|[A-Za-z_\u00aa-\uffff][A-Za-z0-9_'!?\u00aa-\uffff.]*"
    r"|:=|=>|->|<-|≤|≥|≠|\^\^|::|&&|\|\|"
    r"|[^\s]"
)


def strip_lean_comments(text: str) -> str:
    """Blank out Lean comments, preserving newlines and string literals."""
    out = []
    i, n = 0, len(text)
    block = 0
    while i < n:
        c = text[i]
        if block:
            if text.startswith("/-", i):
                block += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                block -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        if text.startswith("/-", i):
            block = 1
            out.append("  ")
            i += 2
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                elif text[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            out.append(text[i:j])
            i = j
            continue
        out.append(c)
        i += 1
    if block:
        raise ValueError("unterminated block comment")
    return "".join(out)


def is_blank_or_comment_line(line: str) -> bool:
    s = line.strip()
    return s == "" or s.startswith("--")


def count_body(raw_body: str) -> tuple[int, int]:
    has_code = False
    for line in raw_body.splitlines():
        if not is_blank_or_comment_line(line):
            has_code = True
            break
    if not has_code:
        return 0, 0
    code = strip_lean_comments(raw_body)
    lines = [ln for ln in code.splitlines() if ln.strip() != ""]
    tokens = TOKEN_RE.findall(code)
    return len(lines), len(tokens)


def split_decl(text: str, start: int) -> tuple[str, str]:
    """Return (header, body) for the declaration beginning at line start.

    header is the declaration text through `:= by`; body is what follows on the
    same line (if any) plus the remaining lines of the declaration.
    """
    lines = text.splitlines(keepends=True)
    # find next top-level boundary
    end = len(lines)
    for j in range(start + 1, len(lines)):
        line = lines[j]
        if not line.strip():
            continue
        if line[0].isspace():
            continue
        if DECL_RE.match(line) or OTHER_TOP_RE.match(line) or line.startswith("--") or line.startswith("/-"):
            end = j
            break
    chunk = "".join(lines[start:end])
    code = strip_lean_comments(chunk)
    m = re.search(r":=\s*by\b", code)
    if not m:
        return code, None
    header = code[: m.end()]
    body = code[m.end():]
    return header, body


def declarations(path: str) -> list[dict]:
    text = open(path, encoding="utf-8").read()
    lines = text.splitlines(keepends=True)
    code = strip_lean_comments(text)
    codelines = code.splitlines(keepends=True)
    decls = []
    for i, line in enumerate(codelines):
        m = DECL_RE.match(line)
        if not m:
            continue
        header, body = split_decl(text, i)
        if body is None:
            body_lines, body_tokens, body_norm = 0, 0, None
        else:
            body_lines, body_tokens = count_body(body)
            body_norm = normalize_body(body)
        decls.append(
            {
                "name": m.group("name"),
                "kind": m.group("kind"),
                "file": path,
                "line": i + 1,
                "modifiers": m.group("mods").split(),
                "body_lines": body_lines,
                "body_tokens": body_tokens,
                "header": normalize_header(header),
                "body_norm": body_norm,
            }
        )
    return decls


def normalize_header(header: str) -> str:
    h = re.sub(r"\b(private|protected)\s+", "", header)
    return " ".join(h.split())


def normalize_body(body: str) -> str:
    code = strip_lean_comments(body)
    return "\n".join(ln.strip() for ln in code.splitlines() if ln.strip() != "")


def main(argv: list[str]) -> int:
    args = argv[1:]
    out_path = None
    if "--json" in args:
        k = args.index("--json")
        out_path = args[k + 1]
        del args[k : k + 2]
    dup_scope = None
    if "--dup-scope" in args:
        k = args.index("--dup-scope")
        dup_scope = set(args[k + 1].split(","))
        del args[k : k + 2]
    paths = args
    all_decls = []
    for p in paths:
        all_decls.extend(declarations(p))
    per_file = {}
    for p in paths:
        per_file[p] = [d for d in all_decls if d["file"] == p]

    by_name: dict[str, list[dict]] = {}
    for d in all_decls:
        by_name.setdefault(d["name"], []).append(d)

    pairs = []
    for name, ds in sorted(by_name.items()):
        if len(ds) < 2:
            continue
        files = {d["file"] for d in ds}
        if len(files) < 2:
            continue
        if dup_scope is not None and not files <= dup_scope:
            continue
        for a in range(len(ds)):
            for b in range(a + 1, len(ds)):
                da, db = ds[a], ds[b]
                if da["body_norm"] is not None and da["body_norm"] == db["body_norm"]:
                    pairs.append(
                        {
                            "name": name,
                            "a": {"file": da["file"], "line": da["line"], "body_lines": da["body_lines"], "body_tokens": da["body_tokens"]},
                            "b": {"file": db["file"], "line": db["line"], "body_lines": db["body_lines"], "body_tokens": db["body_tokens"]},
                            "headers_match": da["header"] == db["header"],
                        }
                    )

    matched_names = {p["name"] for p in pairs}
    one_copy_lines = sum(p["a"]["body_lines"] for p in pairs)
    one_copy_tokens = sum(p["a"]["body_tokens"] for p in pairs)
    header_pairs = [p for p in pairs if p["headers_match"]]
    header_copy_lines = sum(p["a"]["body_lines"] for p in header_pairs)
    header_copy_tokens = sum(p["a"]["body_tokens"] for p in header_pairs)

    targets = {}
    for path, name in TARGETS:
        for d in per_file.get(path, []):
            if d["name"] == name:
                targets[f"{path}:{name}"] = {
                    "line": d["line"],
                    "body_lines": d["body_lines"],
                    "body_tokens": d["body_tokens"],
                }
                break

    result = {
        "arguments": {
            "body_line_rule": "nonblank, noncomment lines after the declaration's `:= by`, including a same-line tactic",
            "token_rule": "lexical tokens after comment and blank-line removal; whitespace insignificant",
            "duplicate_rule": "same name in two files, normalized body equal (comments, blank lines, per-line surrounding whitespace removed)",
            "duplicate_scope": sorted(dup_scope) if dup_scope else [p for p in paths],
        },
        "files": per_file,
        "named_targets": targets,
        "duplicates": {
            "pair_count": len(pairs),
            "distinct_names": len(matched_names),
            "one_copy_body_lines": one_copy_lines,
            "one_copy_body_tokens": one_copy_tokens,
            "header_match_pair_count": len(header_pairs),
            "header_match_one_copy_body_lines": header_copy_lines,
            "header_match_one_copy_body_tokens": header_copy_tokens,
            "pairs": pairs,
        },
    }
    payload = json.dumps(result, indent=2)
    if out_path:
        with open(out_path, "w", encoding="utf-8") as fh:
            fh.write(payload + "\n")
    else:
        print(payload)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

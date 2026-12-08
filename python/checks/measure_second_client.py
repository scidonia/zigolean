#!/usr/bin/env python3
"""Measure the second client's proof bodies, declarations and trusted surface.

The script is deterministic and uses only the standard library.  Every unit is
stated in the table: a *line* runs from the declaration's first line containing
``:= by`` through its last line (the line before the next column-0 command, or
EOF); a term-mode declaration has zero proof lines.  A *token* is one
whitespace-split word of that same range.  The transitive-helper row is a
name-based reference closure, not an elaborated dependency graph: comments are
stripped, identifiers are intersected with the column-0 declarations of the
measured file plus ``BuilderPath``, ``Target``, ``Ownership`` and ``Value``,
and shadowing or higher-order references are not resolved.
"""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OWNERS = ("SecondClient", "BuilderPath", "Target", "Ownership", "Value")
OWNER_PATHS = {
    "SecondClient": "Zigolean/Python/SecondClient.lean",
    "BuilderPath": "Zigolean/Python/BuilderPath.lean",
    "Target": "Zigolean/Python/Target.lean",
    "Ownership": "Zigolean/Python/Ownership.lean",
    "Value": "Zigolean/Python/Value.lean",
}
KINDS = ("structure", "inductive", "def", "theorem", "lemma")
START_RE = re.compile(r"^(structure|inductive|def|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.?!]*)")
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.?!]*")


def strip_comments(text):
    """Replace line and (nested) block comments with spaces, keeping newlines."""
    out = []
    i, depth = 0, 0
    while i < len(text):
        if depth == 0 and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def declarations(lines):
    """Column-0 declarations with their [start, end] line indices."""
    starts = [(i, m.group(1), m.group(2))
              for i, line in enumerate(lines)
              for m in [START_RE.match(line)] if m]
    bounds = [i for i, line in enumerate(lines) if line.strip() and line[0] not in " \t"]
    result = []
    for i, kind, name in starts:
        later = [b for b in bounds if b > i]
        end = (min(later) - 1) if later else len(lines) - 1
        while end > i and not lines[end].strip():
            end -= 1
        result.append({"start": i, "end": end, "kind": kind, "name": name})
    return result


def prove_metrics(lines, start, end):
    body = next((j for j in range(start, end + 1) if ":= by" in lines[j]), None)
    if body is None:
        return 0, 0
    text = "\n".join(lines[body:end + 1])
    return end - body + 1, len(text.split())


def read_lean(path):
    raw = path.read_text(encoding="utf-8")
    stripped = strip_comments(raw)
    lines = stripped.splitlines()
    return lines, declarations(lines)


def control_range(lines):
    start = end = -1
    for i, line in enumerate(lines):
        if line.strip() == "namespace Control":
            start = i
        elif line.strip() == "end Control" and start >= 0:
            end = i
            break
    return start, end


def measured(lean_path):
    lines, decls = read_lean(lean_path)
    c0, c1 = control_range(lines)
    rows = []
    for d in decls:
        arm = "control" if c0 < d["start"] < c1 else "client"
        nlines, ntok = prove_metrics(lines, d["start"], d["end"])
        rows.append({**d, "arm": arm, "lines": nlines, "tokens": ntok,
                     "text": "\n".join(lines[d["start"]:d["end"] + 1])})
    return rows


def owner_decls():
    out = {}
    for owner in OWNERS:
        path = ROOT / OWNER_PATHS[owner]
        lines, decls = read_lean(path)
        for d in decls:
            if d["name"] not in out:
                text = "\n".join(lines[d["start"]:d["end"] + 1])
                out[d["name"]] = {"owner": owner, "kind": d["kind"], "text": text}
    return out


def closure(roots, universe):
    seen = set()
    frontier = [r for r in roots if r in universe]
    while frontier:
        name = frontier.pop()
        if name in seen:
            continue
        seen.add(name)
        for tok in set(IDENT_RE.findall(universe[name]["text"])):
            if tok in universe and tok not in seen:
                frontier.append(tok)
    return seen


def markdown(rows, lean_rel):
    print(f"# Second-client measurement\n")
    print(f"Measured file: `{lean_rel}`.  Proof lines run from the first `:= by` "
          f"line to the declaration's last line; term-mode declarations are 0.  "
          f"Tokens are the whitespace split of that range.\n")
    print("| Declaration | Arm | Kind | Proof lines | Proof tokens |")
    print("|---|---|---|---:|---:|")
    for r in sorted(rows, key=lambda r: (r["arm"] != "client", r["start"])):
        print(f"| `{r['name']}` | {r['arm']} | {r['kind']} | {r['lines']} | {r['tokens']} |")
    for arm in ("client", "control"):
        sel = [r for r in rows if r["arm"] == arm]
        print(f"| **{arm.capitalize()} total** ({len(sel)} declarations) | {arm} | — | "
              f"{sum(r['lines'] for r in sel)} | {sum(r['tokens'] for r in sel)} |")
    print(f"| **All total** ({len(rows)} declarations) | both | — | "
          f"{sum(r['lines'] for r in rows)} | {sum(r['tokens'] for r in rows)} |\n")

    failure_names = {"alloc_failure_document", "dict_set_failure_document",
                     "injection_failure"}
    client_success = [r for r in rows
                      if r["arm"] == "client" and r["name"] not in failure_names]
    control_rows = [r for r in rows if r["arm"] == "control"]
    print("## Scope-matched comparison\n")
    print("| Scope | Proof lines | Proof tokens |")
    print("|---|---:|---:|")
    print(f"| Client, success path only (excluding `alloc_failure_document`, "
          f"`dict_set_failure_document`, `injection_failure`) | "
          f"{sum(r['lines'] for r in client_success)} | "
          f"{sum(r['tokens'] for r in client_success)} |")
    print(f"| Client, failure/injection work (3 theorems) | "
          f"{sum(r['lines'] for r in rows if r['name'] in failure_names)} | "
          f"{sum(r['tokens'] for r in rows if r['name'] in failure_names)} |")
    print(f"| Control, key-order and lookup projections | "
          f"{sum(r['lines'] for r in control_rows)} | "
          f"{sum(r['tokens'] for r in control_rows)} |\n")
    print("The control proves projections of the same denotation, not the single "
          "`dictAt` proposition, so the scope-matched row is the fair comparison; "
          "the client's failure/injection work has no control counterpart.  "
          "Term-mode proof bodies count 0 by the stated rule, which understates "
          "the client slightly (`Heap.preserves_trans`, `builds_success`).\n")

    print("## New declarations\n")
    print("| Arm | " + " | ".join(KINDS) + " | Total |")
    print("|---|" + "---:|" * (len(KINDS) + 1))
    for arm in ("client", "control"):
        sel = [r for r in rows if r["arm"] == arm]
        counts = [sum(1 for r in sel if r["kind"] == k) for k in KINDS]
        print(f"| {arm} | " + " | ".join(str(c) for c in counts) + f" | {sum(counts)} |")
    print()

    universe = owner_decls()
    roots = sorted({tok for r in rows for tok in IDENT_RE.findall(r["text"])
                    if tok in universe and universe[tok]["owner"] != "SecondClient"})
    seen = closure(roots, universe)
    print("## Transitive helpers (name-based closure)\n")
    print("External declarations reached from the measured proof bodies; the "
          "measured file's own declarations are not counted as helpers.\n")
    print("| Owner file | Declarations in closure |")
    print("|---|---:|")
    for owner in OWNERS[1:]:
        n = sum(1 for name in seen if universe[name]["owner"] == owner)
        print(f"| {owner}.lean | {n} |")
    print(f"| **Total external distinct** | {len(seen)} |\n")
    print("Limitation: references are matched as identifiers against column-0 "
          "declaration names after comment stripping.  The universe is the five "
          "named project files, so Lean-core `List`/`find?` dependencies are not "
          "counted; 42 is a project-inventory count.  The closure is not an "
          "elaborated dependency graph; shadowed names, notation, tactics and "
          "higher-order uses are not resolved.\n")

    external_trusted = {name for name in seen
                        if re.search(r"(Pre|Effect)$", name)
                        and universe[name]["kind"] == "structure"}
    client_trusted = {r["name"] for r in rows
                      if r["arm"] == "client" and r["kind"] == "structure"
                      and re.search(r"(Pre|Effect)$", r["name"])}
    trusted = sorted(external_trusted | client_trusted)
    new_trusted = [n for n in trusted if n == "AcquirePre"]
    reused = [n for n in trusted if n != "AcquirePre"]
    print("## One-time soundness cost\n")
    print("| Item | Count | Note |")
    print("|---|---:|---|")
    print(f"| New trusted input premise | {len(new_trusted)} | "
          + ", ".join(f"`{n}`" for n in new_trusted)
          + ": the borrowed pair's denotations and distinctness; `Py_IncRef` is "
            "total, so it adds no outcome contract |")
    print(f"| Reused builder structures | {len(reused)} | "
          + ", ".join(f"`{n}`" for n in reused)
          + ": the P3 call pre/effect and unwind/commit contracts |")
    print("| New anchor records | 1 | `DictBody` in `SecondClientChecks.lean` |")
    print("| Expected new axioms | 0 | `#print axioms` census in "
          "`SecondClientChecks.lean`; not executed here |")
    print()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="Zigolean/Python/SecondClient.lean",
                        help="Lean source relative to the repository root")
    args = parser.parse_args()
    lean_path = Path(args.lean)
    if not lean_path.is_absolute():
        lean_path = ROOT / lean_path
    if not lean_path.is_file():
        sys.exit(f"missing Lean source: {lean_path}")
    markdown(measured(lean_path), args.lean)


if __name__ == "__main__":
    main()

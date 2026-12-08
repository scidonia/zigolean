#!/usr/bin/env python3
"""Merge one P4 candidate's JSONL rows and print the distribution evidence.

Run under an interpreter that has ``zigolean_json`` installed:

    python p4_report.py --corpus /tmp/p4-corpus --rows /tmp/p4-zig.jsonl \\
        /tmp/p4-stdlib.jsonl --meta /tmp/p4-meta.json

The report records the environment and wheel identity from ``--meta``, the
acceptance and full error class for every corpus document, typed agreement
with ``json.loads``, fused throughput, the selected A parse and materialise
phases, refusal latency, fresh-worker peak RSS, and the pass/fail checks the
P4 acceptance criteria rest on.  It exits nonzero if a check fails.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def load_rows(paths):
    rows = []
    for path in paths:
        for line in Path(path).read_text(encoding="utf-8").splitlines():
            if line.strip():
                rows.append(json.loads(line))
    return rows


def index(rows):
    docs = {}
    timings = {}
    rss = {}
    caps = {}
    counter_rows = {}
    for row in rows:
        kind = row["type"]
        if kind == "doc":
            docs[(row["candidate"], row["doc"])] = row
        elif kind == "timing":
            timings[(row["candidate"], row["doc"], row["phase"])] = row
        elif kind == "rss":
            rss[(row["candidate"], row["doc"])] = row
        elif kind == "capability":
            caps[row["candidate"]] = row
        elif kind == "counters":
            counter_rows[row["candidate"]] = counter_rows.get(row["candidate"], 0) + 1
    return docs, timings, rss, caps, counter_rows


def timing(timings, candidate, doc, phase="fused"):
    return timings.get((candidate, doc, phase))


def short_error(error):
    if error is None:
        return "accept"
    return error.splitlines()[0][:90]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--corpus", required=True)
    parser.add_argument("--rows", nargs="+", required=True)
    parser.add_argument("--meta")
    args = parser.parse_args()

    corpus = Path(args.corpus)
    manifest = json.loads((corpus / "manifest.json").read_text(encoding="utf-8"))
    meta = json.loads(Path(args.meta).read_text()) if args.meta else {}
    docs, timings, rss, caps, counter_rows = index(load_rows(args.rows))
    candidates = sorted({row["candidate"] for row in docs.values()})
    zig_candidates = [c for c in candidates if c.startswith("zig-")]
    a_candidate = "zig-A" if "zig-A" in candidates else (zig_candidates[0] if zig_candidates else None)
    failures: list[str] = []

    def check(condition: bool, label: str, detail: str = "") -> None:
        status = "PASS" if condition else "FAIL"
        print(f"{status}: {label}" + (f" — {detail}" if detail else ""))
        if not condition:
            failures.append(label)

    print("== environment")
    for key in (
        "interpreter",
        "cpu",
        "machine",
        "flags",
        "zig",
        "commit",
        "repetitions",
        "wheels",
        "source_sha256",
        "extension_sha256",
        "glibc_symbol_version",
        "manylinux_tag",
    ):
        if key in meta:
            print(f"{key}: {meta[key]}")
    cap = caps.get(a_candidate) if a_candidate else None
    if cap is None:
        print("counters: capability row missing")
    elif cap.get("counters"):
        print(f"counters: available ({counter_rows.get(a_candidate, 0)} row(s))")
    else:
        print(
            "counters: unavailable (extension does not export _reset_counters/_counters); "
            "no counter value is inferred"
        )
    print()

    kinds = {}
    for entry in manifest:
        kinds[entry["kind"]] = kinds.get(entry["kind"], 0) + 1
    print(
        f"== corpus: {len(manifest)} documents, {sum(e['bytes'] for e in manifest)} bytes, "
        f"kinds {kinds}"
    )
    print()

    print("== documents: acceptance and error class")
    print("doc\tkind\tbytes\t" + "\t".join(candidates) + "\tmatch_stdlib")
    for entry in manifest:
        name = entry["name"]
        cells = []
        match = "-"
        for candidate in candidates:
            row = docs.get((candidate, name))
            cells.append(short_error(row["error"]) if row else "-")
            if candidate == a_candidate and row is not None and row.get("match_stdlib") is not None:
                match = str(row["match_stdlib"])
        print(f"{name}\t{entry['kind']}\t{entry['bytes']}\t" + "\t".join(cells) + f"\t{match}")
    print()

    print("== policy cases: full errors")
    for entry in manifest:
        name = entry["name"]
        if entry["kind"] not in ("invalid", "construction-failure"):
            continue
        print(f"-- {name} ({entry['kind']}, {entry['bytes']} bytes)")
        for candidate in candidates:
            row = docs.get((candidate, name))
            if row is None:
                continue
            print(f"   {candidate}: {row['error'] if not row['accepted'] else 'accepted'}")
    print()

    accepted_mismatch = [
        (candidate, name, row.get("diff"))
        for (candidate, name), row in docs.items()
        if row.get("match_stdlib") is False
    ]
    print("== checks")
    check(
        not accepted_mismatch,
        "every accepted document matches json.loads on type, value and dict order",
        f"{len(accepted_mismatch)} mismatches",
    )
    for candidate, name, diff in accepted_mismatch:
        print(f"MISMATCH {candidate} {name}: {diff}")

    if a_candidate:
        unexpected_accept = []
        wrong_refusal = []
        for entry in manifest:
            if entry["kind"] not in ("valid", "invalid", "construction-failure"):
                continue
            row = docs.get((a_candidate, entry["name"]))
            if row is None:
                failures.append(f"missing row {entry['name']}")
                continue
            error = row["error"]
            if entry["kind"] == "valid":
                if not row["accepted"]:
                    wrong_refusal.append(entry["name"])
            elif entry["kind"] == "invalid":
                if row["accepted"]:
                    unexpected_accept.append(entry["name"])
                elif not error.startswith("DecodeError:"):
                    wrong_refusal.append(f"{entry['name']} ({error.split(':', 1)[0]})")
            else:  # construction-failure
                if row["accepted"]:
                    unexpected_accept.append(entry["name"])
                elif error.startswith("DecodeError:") or not error.startswith("ValueError:"):
                    wrong_refusal.append(f"{entry['name']} ({error.split(':', 1)[0]})")
        check(not unexpected_accept, "every synthetic invalid document is refused", str(unexpected_accept))
        check(not wrong_refusal, "refusals use the documented exception class", str(wrong_refusal))

    print()
    print("== fused throughput (median ns/op, MB/s, [min..max] ns)")
    print("doc\tbytes\t" + "\t".join(candidates))
    for entry in manifest:
        name = entry["name"]
        cells = []
        for candidate in candidates:
            row = timing(timings, candidate, name)
            if row:
                cells.append(
                    f"{round(row['median_ns'])} ns/{row['mbps']:.1f} MB/s "
                    f"[{round(row['min_ns'])}..{round(row['max_ns'])}]"
                )
            else:
                cells.append("-")
        if any(c != "-" for c in cells):
            print(f"{name}\t{entry['bytes']}\t" + "\t".join(cells))
    print()

    if a_candidate:
        print("== selected A phases (median ns/op, MB/s)")
        print("doc\tparse_ns\tparse_MBps\tmaterialize_ns\tmaterialize_MBps\tfused_ns\tfused_MBps")
        for entry in manifest:
            name = entry["name"]
            parse = timing(timings, a_candidate, name, "parse")
            mat = timing(timings, a_candidate, name, "materialize")
            fused = timing(timings, a_candidate, name, "fused")
            if parse or mat or fused:
                def fmt(row):
                    return f"{round(row['median_ns'])}\t{row['mbps']:.1f}" if row else "-\t-"

                print(
                    f"{name}\t{fmt(parse)}\t{fmt(mat)}\t"
                    f"{round(fused['median_ns'])}\t{fused['mbps']:.1f}"
                    if fused
                    else f"{name}\t{fmt(parse)}\t{fmt(mat)}\t-\t-"
                )
        print()

    shared = [
        entry
        for entry in manifest
        if entry["bytes"] >= 1000
        and all(
            docs.get((candidate, entry["name"]), {}).get("accepted")
            and timing(timings, candidate, entry["name"])
            for candidate in candidates
        )
    ]
    if shared:
        print(
            f"== shared policy subset aggregate ({len(shared)} documents >=1000 B accepted by every candidate)"
        )
        for candidate in candidates:
            total_bytes = sum(entry["bytes"] for entry in shared)
            total_ns = 0
            for entry in shared:
                row = timing(timings, candidate, entry["name"])
                assert row is not None
                total_ns += row["median_ns"]
            if total_ns:
                print(
                    f"  {candidate}: {total_bytes / (total_ns / 1e9) / 1e6:.1f} MB/s "
                    f"over {total_bytes} bytes"
                )
        print()

    print("== refusal latency (median ns/op)")
    print("doc\t" + "\t".join(candidates))
    for entry in manifest:
        name = entry["name"]
        rows = {c: timing(timings, c, name, "refused") for c in candidates}
        if any(rows.values()):
            cells = []
            for candidate in candidates:
                row = rows[candidate]
                cells.append(f"{round(row['median_ns'])}" if row else "-")
            print(f"{name}\t" + "\t".join(cells))
    print()

    if rss:
        print("== peak process RSS in fresh workers (KiB, median [min..max])")
        print("doc\tbytes\t" + "\t".join(candidates))
        for entry in manifest:
            name = entry["name"]
            cells = []
            present = False
            for candidate in candidates:
                row = rss.get((candidate, name))
                if row:
                    present = True
                    cells.append(
                        f"{row['median_peak_kib']} [{row['min_peak_kib']}..{row['max_peak_kib']}]"
                    )
                else:
                    cells.append("-")
            if present:
                print(f"{name}\t{entry['bytes']}\t" + "\t".join(cells))
        print()

    print("== P4 checks")
    wheels = meta.get("wheels") or {}
    if wheels:
        check(
            wheels.get("A") == wheels.get("A-rebuild"),
            "the two builds of the source are byte-identical",
            f"A={wheels.get('A')}",
        )
    cap = caps.get(a_candidate) if a_candidate else None
    if cap is not None and meta.get("extension_sha256"):
        check(
            cap.get("extension_sha256") == meta["extension_sha256"],
            "the installed extension is the one extracted from the recorded wheel",
            f"installed={cap.get('extension_sha256')}",
        )
    if meta.get("extension_sha256") and meta.get("installed_extension_sha256"):
        check(
            meta["extension_sha256"] == meta["installed_extension_sha256"],
            "the installed extension file matches the built wheel",
            f"wheel={meta['extension_sha256']}",
        )
    if cap is not None and not cap.get("counters"):
        check(
            counter_rows.get(a_candidate, 0) == 0,
            "no counter rows are fabricated for a wheel without counter hooks",
            str(counter_rows.get(a_candidate, 0)),
        )
    if a_candidate:
        check(a_candidate == "zig-A", "the measured extension exports the selected A tape hooks", a_candidate)
        synth = [e for e in manifest if e["kind"] in ("valid", "invalid", "construction-failure")]
        check(
            all(docs.get((a_candidate, e["name"])) for e in synth),
            "every synthetic corpus document has a row",
            f"{len(synth)} documents",
        )
    else:
        failures.append("no zig candidate rows")
    if failures:
        print()
        print(f"P4 checks: FAIL ({len(failures)}): " + "; ".join(failures))
        sys.exit(1)
    print()
    print("P4 checks: PASS")


if __name__ == "__main__":
    main()

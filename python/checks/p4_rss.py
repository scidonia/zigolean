#!/usr/bin/env python3
"""Decode one document in a fresh process and report peak RSS.

The import's own peak would mask a document's peak, so after the candidate is
imported the process high-water mark is reset (``clear_refs`` mode 5 resets
``VmHWM``/``ru_maxrss`` on Linux).  The baseline is read immediately after the
reset; the peak is read after the decode (or its refusal).  An accepted root
stays alive until after the measurement, so the peak includes the decoded
graph.
"""

from __future__ import annotations

import argparse
import gc
import json
from pathlib import Path


def hwm_kib() -> int:
    with open("/proc/self/status", encoding="ascii") as status:
        for line in status:
            if line.startswith("VmHWM:"):
                return int(line.split()[1])
    raise RuntimeError("VmHWM is unavailable")


def reset_peak() -> None:
    with open("/proc/self/clear_refs", "w", encoding="ascii") as clear:
        clear.write("5")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--candidate", required=True, choices=["zig", "stdlib", "orjson"])
    parser.add_argument("--doc")
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()

    if args.candidate == "zig":
        from zigolean_json import loads
    elif args.candidate == "stdlib":
        from json import loads
    else:
        from orjson import loads

    gc.collect()
    reset_peak()
    baseline = hwm_kib()
    row: dict = {"baseline_kib": baseline}
    if not args.baseline:
        data = Path(args.doc).read_bytes()
        value = None
        error = None
        try:
            value = loads(data)
        except BaseException as exc:  # noqa: BLE001
            error = f"{type(exc).__name__}: {exc}"
        peak = hwm_kib()
        row.update(
            {
                "peak_kib": peak,
                "delta_kib": peak - baseline,
                "type": type(value).__name__ if error is None else None,
                "length": len(value) if error is None and hasattr(value, "__len__") else None,
                "error": error,
            }
        )
        # Keep the root alive through the measurement.
        if value is not None:
            row["alive"] = True
    print(json.dumps(row, sort_keys=True))


if __name__ == "__main__":
    main()

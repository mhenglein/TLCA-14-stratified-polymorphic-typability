#!/usr/bin/env python3
"""Run from formal/ with lake env python3 ../scripts/bench.py. Output CSV."""
import csv
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = [
    ("var", 2, 10, "yes"),
    ("xx", 2, 10, "yes"),
    ("II", 2, 10, "yes"),
    ("fallback", 2, 40, "yes"),
    ("DI", 1, 100, "no"),
    ("DI", 2, 50, "yes"),
    ("omega", 1, 120, "no"),
    ("DI", 2, 42, "open"),
    ("omega", 2, 120, "open"),
    ("DP2", 2, 45, "open"),
    ("erased", 2, 45, "open"),
    ("hidden", 2, 45, "open"),
]
HEADER = ("term,n,limit,status,layers,states,peak_width,old_exp,new_exp,"
          "old_layers,address_layers,local_layers,run_ns,process_peak_bytes,platform").split(",")


def sample(name, n, limit, expected):
    # Collect peak resident memory separately for each fresh Lean process.
    args = ["lean", "--run", "ContactBench.lean", name, str(n), str(limit)]
    with tempfile.TemporaryFile(mode="w+t") as output:
        with subprocess.Popen(args, cwd=ROOT / "formal", stdout=output) as proc:
            _, code, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(code)
            output.seek(0)
            line = output.read().strip()
            if proc.returncode or line.count(",") != 9:
                raise SystemExit(f"{args} failed\n{line[:800]}")
    status, *fields = line.split(",")
    layers, states, peak, f, e, old, small, local, ns = map(int, fields)
    rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    if (status != expected or not (0 < peak <= states and layers <= limit)
            or not (e <= f and small <= old and layers <= local)
            or (status == "open" and layers != limit) or not (rss and ns)):
        raise SystemExit(f"Unexpected result {args}\n{line}")
    return [name, n, limit, status, *fields, rss, platform.system() + "-" + platform.machine()]


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("Only --check is supported")
    check = len(sys.argv) > 1
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if not check:
        writer.writerow(HEADER)
    rows = []
    for case in CASES:
        row = sample(*case)
        rows.append(list(map(str, row[:-3])))
        if not check:
            writer.writerow(row)
            sys.stdout.flush()
    if check:
        with (ROOT / "results" / "local-bench.csv").open() as source:
            saved = list(csv.reader(source))
        if saved[0] != HEADER or [r[:-3] for r in saved[1:]] != rows:
            raise SystemExit("Status, layer, state, or bound mismatch")
        print(f"PASS {len(rows)} deterministic rows. Timings and RSS vary.")


if __name__ == "__main__":
    main()

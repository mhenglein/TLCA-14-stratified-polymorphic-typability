#!/usr/bin/env python3
"""Check concrete proofs and time selected direct executions of the full machine.

From formal, run lake env python3 ../scripts/joint_supply_replay.py.
Build JointSupplySharpExact and JointSupplyShortDelay first.
"""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if __package__:
    from . import joint_supply as joint
    from .joint_supply_certificate import certificate
else:
    import joint_supply as joint
    from joint_supply_certificate import certificate

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"


def hold(t, d):
    for _ in range(d):
        t = [t]
    return t


def walk(t, a, d):
    for _ in range(d):
        t = [t, a]
    return t


def cases():
    yield "empty", 2, {}, [], "ACCEPT"
    yield "variable", 2, {"x": 2}, ["x"], "ACCEPT"
    yield "local", 2, {"x": 2}, [["let", "u", "x", "u"]], "ACCEPT"
    yield "self", 2, {"x": 2}, [["x", "x"]], "CYCLE"
    yield "unused", 2, {"x": 2}, [["let", "u", ["x", "x"], "x"]], "CYCLE"
    slots = dict(x=2, y=2)
    for name, value, verdict in [("local-only", "x", "ACCEPT"), ("shadow", "y", "CYCLE")]:
        t = ["fn", "f", "z", ["z", "y"], ["let", "x", value, ["f", "x"]]]
        yield name, 2, slots, [t], verdict
    inner = ["f", ["x"]]
    for extra in (0, 1):
        t = ["fn", "f", "z", ["z", "y"], ["f", hold(inner, extra)]]
        yield f"nested-{extra}", 2, slots, [t], "ACCEPT" if extra else "CYCLE"
    t = ["fn", "f", "z", ["fn", "g", "q", ["q", "y"], ["g", ["z", "y"]]], ["f", ["x"]]]
    yield "under-supplier", 2, slots, [t], "ACCEPT"
    t = ["fn", "f", "q", "q", ["fn", "g", "p", "p", ["g", ["f", "x"]]]]
    yield "nested-heads", 3, dict(x=3), [t], "ACCEPT"
    for n in (2, 3, 4, 5):
        j = n - 1
        for different in (0, 1):
            b = n + different
            conflict = "CONFLICT" if different else "ACCEPT"
            cycle = "CYCLE" if different else "ACCEPT"
            key = f"{n}-{different}"
            s = dict(X=n, Z=b, Y=n)
            for family, d, expected in (("direct", n-2, cycle), ("probe", j, conflict),
                                        ("minimum", max(0, n-3), cycle)):
                body = walk("x", "Y", j)
                if family == "minimum" and j > 1:
                    body = ["let", "u", ["x", "Y"], walk("u", "Y", j - 1)]
                recv = ["let", "_", ["f", hold("X", d)], ["f", hold("Z", d)]]
                terms = [["fn", "f", "x", body, recv]]
                if family == "probe":
                    terms.append(["X", "Y"])
                yield family + "-" + key, n, s, terms, expected
            copies = [["let", "x", hold(i, j), walk("x", "Y", j)] for i in ("X", "Z")]
            yield "copies-" + key, n, s, copies + [["X", "Y"]], "ACCEPT"
            slots = dict(r=n, x=n, z=b, y=n)
            yield "C119-" + key, n, slots, [["x", "y"], ["r", "x"], ["r", "z"]], conflict
            left = ["let", "u", "z", ["f", ["r", "u"]]]
            right = ["let", "u", "x", walk(["f", ["r", "u"]], "y", j)]
            t = ["fn", "f", "q", ["q", "q"], ["let", "_", left, right]]
            yield "local-head-" + key, n, slots, [t], cycle
            t = ["let", "u", hold("r", n), ["let", "_", ["c", "u"], ["d", "u"]]]
            rest = [["c", hold("x", j)], ["d", hold("z", j)], ["x", "y"]]
            yield "local-value-" + key, n, dict(slots, c=n, d=n), [t] + rest, conflict
    for d in (0, 1, 2):
        n = d + 4
        body = ["let", "_", walk([walk("x", "w", d), hold("w", n + 1)], "w", 2), "x"]
        recv = ["let", "_", ["f", hold("X", d)], [walk(["f", hold("z", d + n)], "w", d), "v"]]
        terms = [["fn", "f", "x", body, recv], ["z", "w"]]
        slots = dict(X=n, z=n + 1, w=n, v=n)
        yield f"sharp-{d}", n - 1, slots, terms, "CONFLICT"


    for j in range(5):
        n = j + 2
        slots = dict(X=n, Z=n+1, Y=n)
        a, b = ["f", hold("X", j)], ["f", hold("Z", j)]
        short = ["short", "f", ["Y"] * j]
        # Use a literal unused lambda for the discarded result, as in Short.remaining.
        yield f"short-path-{j}", n, slots, [short + [[[b], a]], ["X", "Y"]], "ACCEPT"
        t = short + [["let", "X", "Z", ["f", hold("X", j)]]]
        yield f"short-shadow-{j}", n, slots, [t], "ACCEPT"
        side = (["Y", "Z"] * j)[:j]
        t = ["short", "f", side, ["f", hold(a, j)]]
        yield f"short-nested-{j}", n, slots, [t], "ACCEPT"
        t = short + [["r", a]]
        yield (f"short-conflict-{j}", n, dict(slots, r=n),
               [t, ["r", "Z"], ["X", "Y"]], "CONFLICT")

    s = dict(X=3, Z=4, Y=3)
    for key, t, ans in [
        ("lost", ["short", "f", [["X", "X"]], "Y"], "CYCLE"),
        ("payload", ["short", "f", ["Y"], ["f", [["X", "X"]]]], "CYCLE"),
        ("idle", ["short", "f", [], "Y"], "ACCEPT"),
        ("rebound", ["short", "f", ["Y"], ["let", "f", "X", "f"]], "ACCEPT"),
        ("side", ["short", "f", [["short", "g", [], ["g", "Y"]]], ["f", ["X"]]], "ACCEPT"),
        ("under", [["short", "f", ["Y"], ["f", ["Z"]]]], "ACCEPT"),
        ("inner", ["short", "f", ["Y"], ["short", "g", [], ["f", [["g", "X"]]]]], "ACCEPT"),
        ("head", ["fn", "g", "x", ["short", "f", [], ["f", "x"]], ["g", "X"]], "ACCEPT"),
        ("body", ["short", "f", [], ["fn", "g", "x", ["f", "x"], ["g", "X"]]], "ACCEPT"),
        ("local", ["let", "Y", "Z", ["short", "f", ["Y"], ["f", ["Y"]]]], "ACCEPT"),
    ]:
        yield "short-" + key, 3, s, [t], ans


def read(*args, root=ROOT):
    return subprocess.check_output(args, cwd=root, text=True).strip()


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


def crosscheck(name, n):
    # These equations check the rendered de Bruijn terms and graphs against
    # the independent definitions in the symbolic proofs, by reduction.
    if name.startswith("short-path-"):
        j = n - 2
        return (f"example : terms = [trial {j} {j} {j},probe] := rfl\n"
                f"example : residual = [Short.rest {j},probe] := rfl\n"
                f"example : trees = [Short.remaining {j},probeGraph] := rfl\n")
    if name.startswith("sharp-"):
        d = n - 3
        return (f"example : terms = Sharp.terms {d} := rfl\n"
                f"example : trees = Sharp.graphs {d} := rfl\n"
                f"example : Contact.Local.decideTerm {n+1} (original 4 lengths terms) = true :=\n"
                f"  (Sharp.sharp {d}).2.2.1\n"
                f"example : ¬ test {n+1} (Sharp.seeds {d}) trees := Sharp.rejects {d}\n")
    if name.startswith(("direct-", "probe-")):
        extra = name.startswith("probe-")
        d = n - 1 if extra else n - 2
        ts = ",probe" if extra else ""
        es = ",probeGraph" if extra else ""
        return (f"example : terms = [trial {n-1} {d} {d}{ts}] := rfl\n"
                f"example : trees = [trialGraph {n-1} {d} {d}{es}] := rfl\n")
    return ""


def verify_batch(path, batch):
    path.write_text("import FrontierResearch.JointSupplySharpExact\n"
                    "import FrontierResearch.JointSupplyShortDelay\n" + "\n".join(batch))
    result = subprocess.run(["lean", str(path)], cwd=FORMAL, capture_output=True, text=True)
    log = result.stdout + result.stderr
    expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    if result.returncode or "sorryAx" in log or log.count(expected) != len(batch):
        raise RuntimeError(log[:4000] or f"Lean exited with status {result.returncode}")


def execute(path, proof, n, m, seconds):
    # Use the same input declarations as the proof, with no invocation
    # of the proof or the Python solver in the decision itself.
    source = proof.split("def trees", 1)[0]
    source += (f"def evaluate : IO Unit := IO.println (Contact.Local.decideTerm {n} "
               f"(original {m} lengths terms))\nend Sample\ndef main := Sample.evaluate\n")
    path.write_text(source)
    try:
        p = subprocess.run(["lean", "-M", "512", "--run", str(path)], cwd=FORMAL,
                           capture_output=True, text=True, timeout=seconds)
    except subprocess.TimeoutExpired:
        return "UNKNOWN"
    answer = p.stdout.strip()
    if p.returncode or answer not in {"true", "false"}:
        raise RuntimeError(p.stdout + p.stderr)
    return answer


def run(seconds):
    rows, batch, generated = [], [], []
    inputs = list(cases())
    chosen = {"empty", "variable", "local", "self", "local-only", "direct-2-0",
              "direct-2-1", "probe-2-1", "C119-2-1"}
    work = ROOT / "work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        for i, (name, n, slots, terms, expected) in enumerate(inputs):
            answer = joint.check(n, slots, terms)
            if answer != expected:
                raise RuntimeError((name, answer, expected))
            proof = certificate(n, slots, terms)
            execute_result = "NOT_RUN"
            if seconds and name in chosen:
                execute_result = execute(Path(tmp)/"Raw.lean", proof, n, len(slots), seconds)
                boolean = "true" if answer == "ACCEPT" else "false"
                if execute_result not in ("UNKNOWN", boolean):
                    raise RuntimeError((name, answer, execute_result))
            extra = crosscheck(name, n)
            proof = proof.replace("end Sample", extra + "end Sample").replace("Sample", f"Sample{i}")
            if batch:
                proof = proof.split("namespace ", 1)[1]
                proof = "namespace " + proof
            generated.append(proof)
            batch.append(proof)
            rows.append({"case": name, "order": n, "comparison": answer,
                         "machine_execution": execute_result})
            if len(batch) == 8 or i + 1 == len(inputs):
                verify_batch(Path(tmp)/"Answers.lean", batch)
                batch.clear()

    tracked = read("git", "ls-files", "--", "formal/FrontierResearch", "formal/lean-toolchain",
                   "scripts/joint_supply*.py", "tests/test_joint_supply.py").splitlines()
    files = {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in tracked}
    return {
        "revision": read("git", "rev-parse", "HEAD"),
        "python": sys.version.split()[0],
        "lean": read("lean", "--version", root=FORMAL),
        "source_manifest_sha256": digest(json.dumps(files, sort_keys=True)),
        "inputs_sha256": digest(json.dumps(inputs)),
        "certificates_sha256": digest("".join(generated)),
        "generated_machine_proofs": len(rows),
        "certificate_replay": "PASS",
        "checked_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "source_and_graph_pairs_checked_by_reduction": sum(bool(crosscheck(k, n)) for k,n,*_ in inputs),
        "comparison_counts": dict(Counter(r["comparison"] for r in rows)),
        "machine_execution_counts": dict(Counter(r["machine_execution"] for r in rows)),
        "machine_wall_seconds_per_case": seconds,
        "machine_lean_memory_option_mib": 512,
        "note": ("Each certificate proves the full machine result on the emitted term. "
                 "UNKNOWN is a wall timeout on separate direct execution. "
                 "NOT_RUN means no direct execution was requested for that case."),
        "cases_in_order": [[r["case"], r["order"], r["comparison"], r["machine_execution"]]
                           for r in rows],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=int, default=5, help="Per execution, 0 for proofs alone")
    args = parser.parse_args()
    if args.seconds < 0:
        parser.error("Use nonnegative seconds")
    print(json.dumps(run(args.seconds), indent=2))

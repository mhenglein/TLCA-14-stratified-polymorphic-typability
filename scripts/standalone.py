#!/usr/bin/env python3
"""Build and replay a single Lean file for the local decision and failure theorem."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

FORMAL = Path(__file__).resolve().parents[1] / "formal"
# The exact local test needs neither the old clocks nor the reference walkers.
OMIT = {"ContactClock", "ContactWalkExact", "ContactWalk", "ContactCutoff",
        "ContactAddressPrice", "BatchMachine", "BatchSound", "BatchWeight",
        "BatchFresh"}
# Omit whole blocks of historical declarations. Endpoints are exclusive.
CUT = {
    "ContactCert": [("abbrev Position", "/-- A depth certificate"), ("def rejects ", "end Frontier")],
    "ContactTight": [("def sendMarks ", "end Frontier")],
    "ContactAddress": [("def addressBound ", "end Frontier")],
    "ContactGame": [("def Play ", "end Frontier")],
    "ContactProgram": [("/-- The opponent", "def nodes "), ("def Wins ", "end Frontier")],
    "ContactSound": [("theorem Play.sound ", "end Frontier")],
    "Capacity": [("/-- Path bound", "end Frontier")],
    # Keep the type substitution lemmas shared with the previous game.
    "BatchValue": [("open Ty Msg Reply", "def replace "), ("def read ", "/-- Even")],
    "BatchReplay": [("open Ty Msg Reply", "theorem replaceScope "), ("theorem expose ", "end Frontier")],
    "ContactTiming": [("theorem costMem ", "end Frontier")],
    "ContactTrace": [("theorem Play.finish ", "end Frontier")],
    "ContactComplete": [("theorem deadline ", "end Frontier")],
    "ContactExact": [("theorem interrupt ", "/-- Both the game"), ("theorem start ", "end Frontier")],
    "ContactCutBoard": [("theorem oneMessage ", "end Frontier")],
    "ContactAddressCut": [("theorem compressed ", "end Frontier")],
}
ROOTS = ("Contact.Local.exactDecision", "Contact.Local.certificateExact")
CHECKS = """
#check_failure FrontierResearch.Typable
#check_failure FrontierResearch.Ty
#check_failure FrontierResearch.Deriv
"""
BARRIERS = """
#check_failure FrontierResearch.Contact.Walk.tightVerdict
#check_failure FrontierResearch.Contact.Walk.run
#check_failure FrontierResearch.Contact.Walk.cutoff
#check_failure FrontierResearch.Contact.Against
#check_failure FrontierResearch.Contact.Play
#check_failure FrontierResearch.Contact.Local.addressBound
#check_failure FrontierResearch.Batch.Msg
#check_failure FrontierResearch.pathLimit
#check_failure FrontierResearch.Graph
#check_failure FrontierResearch.Bad
"""


def source():
    seen = set()
    out = ["-- Standalone TLCA 14. Generated from the checked Lean sources."]

    def add(name):
        if name in seen:
            return
        seen.add(name)
        src = (FORMAL / "FrontierResearch" / (name + ".lean")).read_text()
        pattern = r"^import FrontierResearch\.(\w+)\n"
        for dep in re.findall(pattern, src, re.M):
            add(dep)
        if name in OMIT:
            return
        src = re.sub(pattern, "", src, flags=re.M)
        for start, end in CUT.get(name, []):
            i = src.index("\n" + start)
            j = src.index("\n" + end, i)
            src = src[:i] + src[j:]
        if name in {"BatchValue", "BatchReplay"}:
            src = src.replace("namespace FrontierResearch.Batch", "namespace FrontierResearch.Batch\nopen Ty")
        out.append(f"-- {name}.lean\nsection\n{src.strip()}\nend")

    add("ContactLocalRun")
    out.append(CHECKS)
    add("ContactLocalTotal")
    out.append(BARRIERS)
    for root in ROOTS:
        out.append("#print axioms FrontierResearch." + root)
    text = "\n\n".join(out) + "\n"
    if re.search(r"^\s*(import|axiom|opaque)\b|\b(sorry|admit|native_decide)\b", text, re.M):
        raise SystemExit("Unexpected dependency or placeholder in bundle")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="also save the checked .lean file")
    args = parser.parse_args()
    text = source()
    with tempfile.TemporaryDirectory(prefix="TLCA-14-alone-") as tmp:
        folder = Path(tmp)
        shutil.copy(FORMAL / "lean-toolchain", folder)
        (folder / "Local.lean").write_text(text)
        print(f"Local.lean · {len(text.splitlines())} lines · Lean core only", flush=True)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=tmp, text=True)
        checker = Path(prefix.strip()) / "bin" / "leanchecker"
        env = dict(os.environ, LEAN_PATH=tmp)
        build = subprocess.run(["lean", "-o", "Local.olean", "Local.lean"], cwd=tmp,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
        if build.returncode:
            raise SystemExit(build.stdout)
        for root in ROOTS:
            expected = (f"'FrontierResearch.{root}' depends on axioms: "
                        "[propext, Classical.choice, Quot.sound]")
            if expected not in build.stdout.splitlines():
                raise SystemExit(build.stdout)
            print(expected, flush=True)
        print("PASS untyped program and isolation checks", flush=True)
        subprocess.run([checker, "--fresh", "--verbose", "Local"], cwd=tmp, env=env, check=True)
    if args.emit:
        with args.emit.open("x") as f:
            f.write(text)


if __name__ == "__main__":
    main()

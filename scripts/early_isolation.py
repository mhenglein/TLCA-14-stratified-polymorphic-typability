#!/usr/bin/env python3
"""Build the fast driver, then its proofs, with only their actual imports."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"


def run(folder: Path, *args: str) -> str:
    result = subprocess.run(["lake", *args], cwd=folder, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout)
    return result.stdout


def build(folder: Path, name: str, checks: str) -> None:
    seen = set()

    def copy(module: str) -> None:
        if module in seen:
            return
        seen.add(module)
        path = Path("FrontierResearch") / (module + ".lean")
        source = (FORMAL / path).read_text()
        for dep in re.findall(r"^import FrontierResearch\.(\w+)", source, re.M):
            copy(dep)
        shutil.copyfile(FORMAL / path, folder / path)

    copy(name)
    full = "FrontierResearch." + name
    run(folder, "build", full)
    (folder / "Test.lean").write_text(f"import {full}\nopen FrontierResearch\n" + checks)
    result = run(folder, "env", "lean", "Test.lean")
    if "sorryAx" in result:
        raise SystemExit(result)
    print(f"PASS {name} with {len(seen)} local modules")
    print(result.strip())


def main() -> None:
    with TemporaryDirectory(prefix="TLCA-14-early-isolation-") as temp:
        folder = Path(temp)
        (folder / "FrontierResearch").mkdir()
        for file in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "EarlyExamples.lean"):
            shutil.copyfile(FORMAL / file, folder / file)
        build(folder, "ContactEarly", """
#check Contact.Early.verdict
#check_failure FrontierResearch.Ty
#check_failure FrontierResearch.Deriv
#check_failure FrontierResearch.Typable
#check_failure FrontierResearch.Contact.Policy
""")
        actual = run(folder, "env", "lean", "--run", "EarlyExamples.lean")
        if actual != (ROOT / "results" / "early-run.txt").read_text():
            raise SystemExit("Different example output\n" + actual)
        print(f"PASS {len(actual.splitlines())} executable checks")
        build(folder, "ContactEarlyExact", """
#check Contact.Walk.strictlySmaller
#check Contact.Walk.tightExact
#check Contact.Clash.sound
#check Contact.Early.never
#check Contact.Early.exactVerdict
#check Contact.Early.agrees
#print axioms Contact.Walk.tightExact
#print axioms Contact.Early.sound
#print axioms Contact.Early.exactVerdict
#check_failure FrontierResearch.Graph
#check_failure FrontierResearch.structural
#check_failure FrontierResearch.Check.decideOrder
""")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Compile the TLCA 14 papers serially or package their editable sources."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "paper"
OUT = ROOT / "output"
ARCHIVE = OUT / "tlca14-latex.zip"
# Inspect the final pass only. Cross-references can be unsettled on earlier passes.
WARNING = re.compile(
    r"Overfull \\[hv]box|Underfull \\[hv]box|Missing character:|"
    r"^LaTeX(?: Font)? Warning:|^Package [^ ]+ Warning:|^! |"
    r"undefined (references|citations)", re.MULTILINE
)
README = """TLCA 14 — stratified polymorphic typability

The editable articles in paper/ contain their own references and macros.
They need no other project files. Use Python 3.11+ and Tectonic 0.17.0.
In the extracted directory run

    python3 scripts/build_papers.py

The PDFs appear in output/pdf/. For an offline build with the Tectonic
bundle and all needed resources already cached, add --offline.
To build only the main article use

    tectonic paper/local.tex

Authorship and scope are stated in each article. Codex developed the
papers and formalization. This source package omits the Lean project.
The repository contains the proofs, audits, reviews and reproduction notes.

https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability
"""


def package(files: list[Path]) -> None:
    """Archive all local inputs with stable paths, timestamps and permissions."""
    with zipfile.ZipFile(ARCHIVE, "w") as archive:
        for name, data in [("README.txt", README.encode())] + [
            (p.relative_to(ROOT).as_posix(), p.read_bytes())
            for p in [ROOT / "LICENSE", Path(__file__).resolve(), *files]
        ]:
            entry = zipfile.ZipInfo(name)
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED)
    print(ARCHIVE.relative_to(ROOT))


def compile_all(sources: list[Path], offline: bool) -> None:
    command = ["tectonic", "--keep-logs"]
    if offline:
        command.append("--only-cached")
    dest = OUT / "pdf"
    dest.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="TLCA-14-paper-", dir=OUT) as scratch:
        for source in sources:
            run = subprocess.run(
                [*command, "-o", scratch, source], cwd=ROOT,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                timeout=180, env={**os.environ, "RAYON_NUM_THREADS": "1"},
            )
            if run.returncode:
                raise SystemExit(run.stdout[-3000:])
            log = Path(scratch, source.stem + ".log").read_text(errors="replace")
            warnings = [line for line in log.splitlines() if WARNING.search(line)]
            if warnings:
                raise SystemExit(source.name + "\n" + "\n".join(warnings))
            print(source.name, "OK", flush=True)
        for source in sources:
            pdf = Path(scratch, source.stem + ".pdf")
            pdf.replace(dest / pdf.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached resources only")
    parser.add_argument("--package", action="store_true", help="write the source ZIP instead of PDFs")
    options = parser.parse_args()
    papers = sorted(SOURCES.glob("*.tex"))
    if not papers:
        raise SystemExit("No paper/*.tex sources found")
    OUT.mkdir(exist_ok=True)
    if options.package:
        package(papers)
    else:
        compile_all(papers, options.offline)

#!/usr/bin/env python3
"""Compile the TLCA 14 papers serially or package their editable sources."""
import argparse
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "paper"
EPOCHS = SOURCES / "build-epochs.json"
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

    SOURCE_DATE_EPOCH=1797206400 TZ=UTC tectonic paper/local.tex

The builder sets UTC and uses the per-article dates in paper/build-epochs.json
so that unmodified articles retain their original PDF metadata. Use the same
Tectonic bundle as the publication. With the PDFs and ZIP present, run

    python3 scripts/build_papers.py --check

This rebuilds in temporary storage and compares all files byte for byte.

Authorship and scope are stated in each article. Codex developed the
papers and formalization. This source package omits the Lean project.
The repository contains the proofs, audits, reviews and reproduction notes.

https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability
"""


def package(files: list[Path]) -> bytes:
    """Archive all local inputs with stable paths, timestamps and permissions."""
    data_stream = BytesIO()
    with zipfile.ZipFile(data_stream, "w") as archive:
        for name, data in [("README.txt", README.encode())] + [
            (p.relative_to(ROOT).as_posix(), p.read_bytes())
            for p in [ROOT / "LICENSE", Path(__file__).resolve(), EPOCHS, *files]
        ]:
            entry = zipfile.ZipInfo(name)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED)
    return data_stream.getvalue()


def compile_all(sources: list[Path], offline: bool, check: bool) -> None:
    epochs = json.loads(EPOCHS.read_text(encoding="utf-8"))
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
                timeout=180, env={
                    **os.environ, "RAYON_NUM_THREADS": "1", "TZ": "UTC",
                    "SOURCE_DATE_EPOCH": str(epochs.get(source.stem, 1797206400)),
                },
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
            target = dest / pdf.name
            if check:
                if not target.exists() or target.read_bytes() != pdf.read_bytes():
                    raise SystemExit(f"PDF differs or is missing: {target.name}")
            else:
                pdf.replace(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached resources only")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="compare PDFs and ZIP without replacing them")
    action.add_argument("--package", action="store_true", help="write the source ZIP instead of PDFs")
    options = parser.parse_args()
    papers = sorted(SOURCES.glob("*.tex"))
    if not papers:
        raise SystemExit("No paper/*.tex sources found")
    OUT.mkdir(exist_ok=True)
    if options.package:
        ARCHIVE.write_bytes(package(papers))
        print(ARCHIVE.relative_to(ROOT))
    else:
        compile_all(papers, options.offline, options.check)
        if options.check:
            if not ARCHIVE.exists() or ARCHIVE.read_bytes() != package(papers):
                raise SystemExit("Source ZIP differs or is missing")
            print(f"{len(papers)} PDFs and source ZIP match byte for byte")

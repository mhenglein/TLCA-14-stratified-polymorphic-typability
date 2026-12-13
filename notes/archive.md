# Public archive review

13 December 2026 · [#106](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/106) · [starting main](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/8dfd9b559c3a9d3efb9d5a0b6187a98024674a77)

For the current edition, see the [publication record](publication.md). The checks below refer to the linked historical revision.

## Publication

All thirteen existing papers already used editable LaTeX as their only source. Their references and macros are in each file. There were no duplicate Markdown papers or generated Markdown PDFs to retire. The [main PDF](../output/pdf/local.pdf) and [source](../paper/local.tex) retain their public paths. The binding paper adds a separate result.

I exported the tracked paper and PDF directories from the revision above, built the sources serially with Tectonic 0.17.0 and compared the results with Poppler 26.11.0. [All thirteen pairs](../results/archive-papers.txt) agree on page count, layout text, URL sequence and the SHA-256 of all page pixels at 72 dpi. I inspected page thumbnails. I kept the distributed files byte-for-byte. Their PDF metadata can differ between builds.

To repeat, use a clean checkout of the named revision. From the repository root run these commands with the TeX bundle already cached.

```sh
set -e
dest=$(mktemp -d)
for source in paper/*.tex; do
  file=$(basename "$source" .tex).pdf
  tectonic --only-cached -o "$dest" "$source"
  for pdf in "output/pdf/$file" "$dest/$file"; do
    pdfinfo "$pdf" | grep Pages
    pdftotext -layout "$pdf" - | shasum -a 256
    pdfinfo -url "$pdf" | awk 'NR > 1 {print $NF}' | shasum -a 256
    pdftoppm -r 72 "$pdf" | shasum -a 256
  done
done
```

All 413 repository links in the PDFs pointed to files in the history of main. This includes seven links to main itself. Each of the 367 line anchors named a nonempty line. The 25 external destinations were compared between PDFs. This comparison does not establish availability of publisher content.

## Branches and evidence

The starting inventory found 68 earlier topic branches besides the current investigation. All 68 had identical local and GitHub tips in the ancestry of main. Every earlier issue was closed. No open pull request, pending changes, lock, stash, protected topic branch or reference to a topic branch in public links required preserving a branch tip. Ignored content in the old checkouts consisted of generated Lake outputs and Python bytecode. No change was found outside main that needed rescuing.

I retired 67 inactive branches and their clean worktrees first. A check initially stopped when the active research branch advanced. A second check compared main and the exact retirement set. An atomic deletion guarded against a changed remote tip. Each local cleanup used ordinary worktree removal and merged-branch deletion. The previous verification checkout remained available until the last proof worker stopped using it. Final counts, integration hashes and any exceptions are in [the archive issue](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/106). The [registry](../research/INDEX.md), history, provisional findings, objections and checks remain available.

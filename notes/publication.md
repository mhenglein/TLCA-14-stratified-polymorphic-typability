# LaTeX article edition

13 December 2026 · [Release record](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/129) · [Previous edition](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/7cdc63be5e69ca6d84defa48c37153d9cece9a23/paper) · [All papers](../README.md#papers) · [Review](../reviews/publication.md) · [Checksums and render checks](../results/publication.json)

The [first sixteen articles](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/3ee9a141ae3969ebd442df989d0536824f3009d8/paper) are independent LaTeX manuscripts. Each includes its own macros and bibliography. We preserved all public paths, including the [main paper](../output/pdf/local.pdf), and the existing author credit and Codex disclosure. The [publication instructions](../AGENTS.md#publication-standard-for-every-current-and-future-paper) apply to future changes. The approved question, Lean modules, toolchain, axiom inventory and earlier [kernel replay](../results/partners-formal.txt) are unchanged. The original typesetting release added no research claim.

## The complexity of stratified polymorphic typability

15 December 2026 · [Paper](../output/pdf/copies.pdf) · [LaTeX](../paper/copies.tex) · [Review](../reviews/copies.md) · [A041](../research/approaches/A041.md) · [#274](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/274)

First edition. The [initial proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/0430569642a0b045e03d62e23bb3af70541be244) gives both directions of two graph reductions, their size bounds and a monotone circuit projection. The [ten-page draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/804fad64e0ea17ec58a94a79dc771d065b84c39a/output/pdf/copies.pdf) was expanded after independent reading. The [expanded draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/407d5e884c518042d0482517d42609c3bdf3f822/output/pdf/copies.pdf) covers fixed judgements, the explicit dependency on the earlier certificate theorem, the two promises and the separate construction at order three. The [revised proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/a44a5f23a6d1b7c707b2044ce3ebfdb9e05536c7) determines the least order as well. [The 17-page revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/7e2a3638961d35915b08bb0c55f57630783f5ed1/paper/copies.tex) adds the lower and upper orders, including the two forms with restricted computation, and the consequence for rejection witnesses. [Three final clarifications](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/c2ab117e05b6565c20b29baeef80b1ae878fa070) affect only pages 7, 9 and 12. All pages were rendered again, the other 14 page images compared byte-for-byte and the three changed pages inspected again. [References and limits](../sources/copies.md)

Tectonic 0.17.0 compiled all 40 manuscripts from a clean extraction of the [standalone archive](../output/tlca14-latex.zip) offline, one at a time. For revisions of this paper we extracted the package again, rebuilt this article and checked that the other 39 source files, PDFs, build script and build dates were identical to those tested. Recreating the ZIP was byte exact. The [publication receipt](../results/publication.json) covers 319 pages and 1,958 URL annotations, including 17 pages and 75 annotations here. All PDF bytes, page counts, layout text, URL sequences and 72 dpi render hashes matched. The 39 earlier paper records remain unchanged.

The integrator inspected every page of this paper for equation and table fit, headings, spacing, symbols and page transitions. All 55 declaration links resolve to the named lines of the pinned proof. The six external PDF links returned HTTP 200, and Crossref identified all four DOIs. The [proof receipt](../results/copies-check.json) covers the final Lean revision before the last manuscript edit. A first comparison during revision detected the old paper checksum before repackaging. One comparison used an extraction containing just the changed PDF and lacked the unchanged PDFs. Repeating against the full clean extraction passed. The new receipt matches the edited source and PDF. [Build instructions](../docs/reproduction.md#paper)

## When can one move a subterm out of an application?

15 December 2026 · [Paper](../output/pdf/scopepath.pdf) · [Source](../paper/scopepath.tex) · [Review](../reviews/scopepath.md) · [A040](../research/approaches/A040.md) · [#273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273)

First edition. The [proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/4490713ae64e9ea410d666d9e481234004419b5a/formal/FrontierResearch) classifies universal moves on paths of applications. The PDF separates order-by-order necessity, the finite-interval transfer and the open general question. We inspected all eight pages, including both last edges, the short-domain argument, the reduction with the marked input and the declaration table. No glyph, citation, reference or box warnings remained.

Tectonic 0.17.0 rebuilt 39 articles offline from the extracted [source ZIP](../output/tlca14-latex.zip) one at a time. After paper review we repeated the build of the revised article from a new extraction, retaining the other 38 builds after verifying identical sources, PDFs, builder and epochs. The archive reproduced itself. PDF bytes, page counts, layout text, URL sequences and 72 dpi renders matched. The 38 earlier source and PDF pairs are unchanged. [Checksums](../results/publication.json) cover 302 pages. Of 1,883 URL annotations, 1,660 target this repository. We checked these against Git objects, including 1,348 line anchors and all 28 new declaration names. External references were compared as URLs without rechecking every publisher page.

## Sharing both sides of an application

15 December 2026 · [Paper](../output/pdf/crossing.pdf) · [LaTeX](../paper/crossing.tex) · [Independent readings](../reviews/crossing.md) · [A039](../research/approaches/A039.md) · [#272](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/272)

First edition. The paper separates the one-edge and two-sided rules from the arbitrary-body equation, the counterexample on two successive argument edges and the finite path hypothesis. We checked against the [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/00c54ad9b72167fd8082034072d9eaf104b8bab3/formal/FrontierResearch). All 37 earlier source and PDF pairs retain their bytes.

All six new pages were rendered and inspected, including the two bounds on the first page, scope of substitution and generalization, growth argument, graph example, verification links and references. Tectonic 0.17.0 rebuilt all 38 papers serially offline from the [standalone archive](../output/tlca14-latex.zip). Archive rebuilding, PDF bytes, page counts, text, URL sequences and 72 dpi renders matched. [Manifest](../results/publication.json) · 294 pages, 1,840 URL annotations including 1,621 project targets, 1,320 line anchors and 1,318 matched declaration names. External references were compared as URLs. This was not a fresh survey of publisher access.

## When can two calls share an input?

15 December 2026 · [Paper](../output/pdf/overlay.pdf) · [LaTeX](../paper/overlay.tex) · [Independent readings](../reviews/overlay.md) · [A038](../research/approaches/A038.md) · [#271](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/271)

The first edition treats a single bounded attempt on [Q002](../research/questions/Q002.md). The positive result has two separate graph endpoints. The obstruction uses the earlier normal payload and the simultaneous-use theorem. We compared statements, guards, free variables, opening and closing of types, and the receiver translation with the [formal proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/aa4e95192b47fb68c18833cfbc3ae1b1242cfa25/formal/FrontierResearch). All earlier manuscripts and PDFs retain their bytes.

The seven pages were rendered and inspected, including the scope of each quantifier, inference rules, path lists, receiver notation, verification table and bibliography. Tectonic 0.17.0 rebuilt all 37 articles serially and offline from an extracted [source package](../output/tlca14-latex.zip). After the reader corrections we built the new article again from a fresh extraction, reusing the unchanged standalone builds of the other 36 papers after hash comparisons. The archive rebuild was byte-identical. [Checksums](../results/publication.json) cover the sources, PDFs and 72 dpi page renders. Page counts, layout text, URL sequences, pixels and PDF bytes agreed. We checked 1,585 repository targets among 1,800 URL annotations over 288 pages, including 1,293 line anchors. All 1,291 declaration links matched by name. External targets were compared as URLs, without a new survey of their availability.

## When can a shared projection be inlined?

15 December 2026 · [Article](../output/pdf/inline.pdf) · [LaTeX](../paper/inline.tex) · [Reader reports](../reviews/inline.md) · [A037](../research/approaches/A037.md) · [Handoff #269](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/269)

This first edition joins the two projection drafts and the exact argument count. We checked the displayed rule, reconstruction, binder scopes, skipped inputs and both families against the [formal proofs](../formal/README.md#inlining-a-shared-projection). We corrected a declaration link and clarified the scope of the length argument. We inspected all six pages, including the inference rules, examples, cross-references, verification table and bibliography. We rechecked changed pages after revision. The final build reported no missing glyph, box, reference or citation warning.

Tectonic 0.17.0 rebuilt all 36 articles serially from an extracted [standalone archive](../output/tlca14-latex.zip) offline. For the revised paper we used a new extraction and retained the clean builds of the other 35 after checking identical source, builder and epochs. The ZIP reproduced itself. Every PDF matched in bytes, page count, layout text, ordered links and 72 dpi pixels. The [manifest](../results/publication.json) now reflects the local and walks editions already on the base branch. No earlier manuscript or PDF changed.

The 281 pages contain 1,740 URL annotations. We checked 1,529 repository targets against the Git history, including 1,258 line anchors. We checked 1,256 declaration links by name and line across 672 source snapshots. We inventoried the remaining 211 external URLs without checking every site's availability.

## When shared projections take different numbers of arguments

[Article](../output/pdf/mixed.pdf) · [LaTeX](../paper/mixed.tex) · [Reader reports](../reviews/mixed.md) · [A035](../research/approaches/A035.md) · [Release #264](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/264)

The first draft exceeded the line width and requested a bold subscript font missing from the offline bundle. We shortened the lemma and wrote the arity vector as σ. We inspected all eight pages, including both closures, the equations, cases for the domain, links and transitions. After the proof revisions we inspected the seven changed pages again. Page two retained the same render. The final log has no box warning, missing glyph, undefined reference or citation. The standalone package reproduced itself. A clean offline build of the new paper from that package matched the layout text, ordered URL annotations and 72 dpi pixels. All previous 34 source and PDF pairs retained their verified hashes.

The 35 articles contain 275 pages and 1,686 URL annotations. Of these, 1,479 point into the project. We checked 1,221 linked declarations by revision, name and line across 652 source snapshots. The other 207 addresses were inventoried without testing live availability of every external site.

## Following the inputs of shared projections

[Article](../output/pdf/positions.pdf) · [LaTeX](../paper/positions.tex) · [Reader reports](../reviews/positions.md) · [A034](../research/approaches/A034.md) · [Release #253](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/253)

The first build revealed two links to the wrong declaration lines. We corrected both. We inspected the first eight pages and reread each page after expanding the argument. We corrected another declaration link, reduced bibliography spacing to keep the final reference with the others, and checked all nine final pages by direct inspection or pixel identity with the inspected page. We checked the inference rule, table of comparisons, both examples, equations, page transitions, verification table and references. The final log has no box warning, missing glyph, undefined reference or citation. The standalone package reproduced itself. A clean offline build of the new paper from that package matched the layout text, ordered URL annotations and 72 dpi pixels. All previous 33 source and PDF pairs retained their verified hashes.

The 34 articles contain 267 pages and 1,634 URL annotations. Of these, 1,432 point into the project. We checked 1,183 linked declarations by revision, name and line across 626 source snapshots. The other 202 addresses were inventoried without testing live availability of every external site.

## How many arguments of a projection must be compared?

[Article](../output/pdf/calls.pdf) · [LaTeX](../paper/calls.tex) · [Reader reports](../reviews/calls.md) · [A033](../research/approaches/A033.md) · [Release #243](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/243)

The first build revealed a long line and a link to the wrong line of the graph definition. We corrected both. We inspected all eight pages after the repairs and again after the changes to the pruning step, the order-one proof and the case of a single delayed argument. We checked the displayed rules, the worked examples, page transitions, the declaration table and references. After adding links to the official print version, pruning and the fixed-domain lemmas, we rechecked pages 7 and 8. Pages 1 through 6 rendered identically. The final log has no box warning, missing character, undefined reference or citation. The [standalone package](../output/tlca14-latex.zip) reproduced itself. An offline build of the new article from the extracted archive gave the same layout text, ordered URLs and 72 dpi pixels. The previous 32 source and PDF pairs retained their checked hashes.

The 33 articles contain 258 pages and 1,570 URL annotations. Of these, 1,373 point into the project. We checked all 1,138 declaration links by revision, name and line across 594 source snapshots. The other 197 URLs were inventoried without testing availability at every address.

## When the last argument of a projection matters

[Article](../output/pdf/overlap.pdf) · [LaTeX](../paper/overlap.tex) · [Reader reports](../reviews/overlap.md) · [A032](../research/approaches/A032.md) · [Release #237](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/237)

We inspected the eight-page first draft and all nine pages after the proof expansions and the final clarifications about order one. The checks included the five alternatives, the hypotheses on transfer, the displayed equations, and the verification table. No box warning, missing glyph, undefined reference or citation was found. The package reproduced itself. The new article built offline from its extracted source with the same layout text, ordered URL annotations and 72 dpi pixels. The previous 31 pairs retain their checked hashes. Across 250 pages the PDFs contain 1,511 URL annotations including 1,320 project targets. We checked all 1,094 linked declarations by revision, name and line. This is an inventory of the remaining external links, without a claim of availability.

## Counting skipped arguments in stratified polymorphism

[Article](../output/pdf/span.pdf) · [LaTeX](../paper/span.tex) · [Reader reports](../reviews/span.md) · [A031](../research/approaches/A031.md) · [Release #229](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/229)

We inspected all nine pages, including the walk equations, the two skip examples and the hidden call. The final verification paragraph distinguishes the paper corollary for the positive case from the formal statement. We inspected the two revised pages again and compared the other seven renders byte for byte. The log has no box warnings, missing glyphs, unresolved references or undefined citations. The standalone package reproduced itself. An offline build of the new article from that archive matched the text layout, ordered URL annotations and rendered pixels at 72 dpi. All 30 earlier pairs retained their verified hashes. Across 241 pages, 1,459 URL annotations include 1,273 project targets. We checked the names and line numbers of all 1,054 declaration links. This inventory does not attest to the availability of external sites.

## Communication across a closed argument in stratified polymorphism

[Article](../output/pdf/cut.pdf) · [LaTeX](../paper/cut.tex) · [Reader reports](../reviews/cut.md) · [A030](../research/approaches/A030.md) · [Release #223](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/223)

We inspected all ten pages, including the two tables, the displayed elimination rule, the common row of inputs and the conditional time bound. The log has no box warnings, missing glyphs, unresolved references or undefined citations. The standalone package reproduced itself. An offline build from that archive matched the published text layout, ordered URL annotations and pixels at 72 dpi. The earlier 29 pairs retained their checked hashes. The edition has 232 pages and 1,404 URL annotations including 1,223 project targets. We checked all 1,015 declaration names and lines. External links are an inventory, without any claim about availability.

## A pattern obstruction to recognizing stratified polymorphism by normalization

[Article](../output/pdf/shell.pdf) · [LaTeX](../paper/shell.tex) · [Reader reports](../reviews/shell.md) · [A029](../research/approaches/A029.md) · [Release #213](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/213)

We inspected all eleven pages, including the six pattern alternatives, the distinction between the two arities and the counting proof. The final log has no box warnings, missing glyphs, unresolved references or undefined citations. The standalone package reproduced itself. An offline rebuild from that archive matched the published text layout, ordered URL annotations and pixels at 72 dpi. The earlier 28 pairs retained their checked hashes. The edition has 222 pages, with 1,355 URL annotations including 1,183 project targets. We checked all 986 declaration names and lines. External links are an inventory, without any claim about availability.

## A limit of normalization tests for stratified polymorphism

[Article](../output/pdf/rules.pdf) · [LaTeX](../paper/rules.tex) · [Reader reports](../reviews/rules.md) · [A028](../research/approaches/A028.md) · [Release #207](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/207)

The 28th article has seven pages after revision. We inspected every page, including the placement of the projection and weakening proofs, both inductions, the pure-calculus corollary and the references. The log contained no box warnings, missing characters, undefined citations or unresolved references. The standalone package reproduced itself. Its clean offline build matched the published layout text, ordered URLs and rendered pixels at 72 dpi. The other 27 sources and PDFs match their earlier checked hashes. Across 211 pages, 1,317 URL annotations include 1,150 project targets. We checked all 964 declaration names and lines. External annotations are an inventory and do not guarantee access.

## One receiver for simultaneous polymorphic use

[Article](../output/pdf/fixed.pdf) · [LaTeX](../paper/fixed.tex) · [Reader reports](../reviews/fixed.md) · [A027](../research/approaches/A027.md) · [Release #201](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/201)

We inspected all six pages of the 27th article, including the common-domain quantifiers on page one, the three lists of openings on page four and the worked triangle on page five. The log showed no box warnings, missing glyphs, undefined citations or unresolved cross-references. The standalone package reproduced itself. An offline build from the extracted source matched the published layout text, ordered URLs and 72 dpi rendered pixels. The previous 26 sources and PDFs retained their verified hashes. The 204 pages contain 1,284 URL annotations. We checked 1,123 project targets including 947 declaration names and lines. The 161 external annotations are an inventory, without a guarantee that the sites will remain available.

## Simultaneous calls in stratified polymorphism

[Article](../output/pdf/together.pdf) · [LaTeX](../paper/together.tex) · [Reader reports](../reviews/together.md) · [A026](../research/approaches/A026.md) · [Release #196](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/196)

The 26th article runs to eleven pages. We inspected every page, including the displayed criterion on page one, the two normalization formulas on page three, the signed count, the proof using the two projected lookups and the references. The log passed checks for box warnings, missing characters, references and citations. The standalone package reproduced itself. A cached offline build from the extracted source matched the published layout text, URLs in order and rendered pixels at 72 dpi. The other 25 pairs retained their verified hashes. The combined edition has 198 pages with 1,246 URL annotations. The 1,089 project targets resolved against tracked files, including 921 matching declaration anchors. The 157 external addresses were inventoried. This check does not assert continued availability of third-party sites.

## Following first arguments under self-application

[Paper](../output/pdf/chain.pdf) · [LaTeX](../paper/chain.tex) · [Reader reports](../reviews/chain.md) · [A025](../research/approaches/A025.md) · [Release #188](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/188)

The 25th paper adds eleven pages. We reviewed the rendered pages and checked the log for box warnings, missing characters, references and citations. The extracted archive compiled offline with matching layout text, URL order and rendered pixels at 72 dpi. All 24 earlier pairs retained their checked hashes. Repacking the extracted sources reproduced the archive byte for byte.

We checked 187 pages with 1,195 URL annotations, including 1,042 project targets and 885 declaration lines across 434 file revisions. The counts include split annotations. These checks do not establish availability of other sites.

## Copying arguments and following a binding through reduction

[Paper](../output/pdf/guard.pdf) · [LaTeX](../paper/guard.tex) · [Three readings](../reviews/guard.md) · [A024](../research/approaches/A024.md) · [Release #182](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/182)

The 24th paper adds nine pages. We inspected every page of the final build. The log showed no unresolved references, missing characters or box warnings. The offline build from the extracted archive matched layout text, URL sequence and rendered pixels at 72 dpi. The other 23 source and PDF pairs retained their checked hashes. Repacking the extracted sources reproduced the archive byte for byte.

There are 176 pages and 1,120 URL annotations, including 971 project links. We verified all project targets and 826 declaration lines across 405 file revisions. Split annotations affect these counts. External website availability is outside these checks.

## How many arguments must move together?

[Paper](../output/pdf/prefix.pdf) · [Source](../paper/prefix.tex) · [Independent readings](../reviews/prefix.md) · [A023](../research/approaches/A023.md) · [Release #173](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/173)

The 23rd article adds eleven pages. The clean offline build from the extracted ZIP reproduced the PDF's layout text, URL order and rendered pixels at 72 dpi. We inspected all eleven pages. The final log had no box warnings, missing glyphs, unresolved references or citations. All 22 earlier pairs retained their checked hashes and the extracted sources repacked into a byte-identical ZIP.

The edition has 167 pages and 1,058 URL annotations, including 914 project links. We checked project paths and the 778 linked declarations across 380 file revisions. These checks include split annotations and do not assert availability of external websites.

## Moving an unused parameter to its calls

[Paper](../output/pdf/padding.pdf) · [Source](../paper/padding.tex) · [Independent readings](../reviews/padding.md) · [A022](../research/approaches/A022.md) · [Release #162](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/162)

The new article has nine pages. We inspected every page and compared the offline build from the extracted ZIP with the PDF by layout text, URL order and 72 dpi pixels. There were no missing glyphs, unresolved references or citations, or box warnings. The earlier 21 source and PDF pairs retain their checked hashes. The script, license and build instructions are unchanged. The extracted sources repack into the same ZIP byte for byte.

The edition has 156 pages and 990 URL annotations, including 850 project links. All 725 linked declarations match their named lines across 353 file revisions. Counts include split links. We checked project targets locally. This does not certify the availability of external sites.

## Moving an argument between calls

[Moving an argument between calls in stratified polymorphism](../output/pdf/redirect.pdf) is the 21st manuscript. [Source](../paper/redirect.tex) · [Independent review](../reviews/redirect.md) · [Research record](../research/approaches/A021.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/157)

The clean offline build from the standalone ZIP reproduced all ten rendered pages, layout text and URL sequence. Each page was inspected. There were no unresolved references or citations, missing glyphs, overfull boxes or underfull boxes. All 20 prior sources and PDFs retain their verified hashes. The build script, package instructions and license are unchanged. Repacking the clean extraction reproduced the ZIP byte for byte.

The edition has 147 pages and 923 URL annotations, including 787 project links. All 670 linked Lean declarations match their named lines across 333 file revisions. Counts include split links. External site availability is outside the link check.

## Two copies of one normal form

[Two copies of one normal form in stratified polymorphism](../output/pdf/square.pdf) is the twentieth manuscript. [Source](../paper/square.tex) · [Independent review](../reviews/square.md) · [Research record](../research/approaches/A020.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/150)

All seven pages were rendered and inspected individually. The offline build from a clean extraction matched the layout text, URL sequence and 72 dpi images. The final log had no unresolved references or citations, missing glyphs, overfull boxes or underfull boxes. All nineteen earlier sources and PDFs, the build script, instructions and license retain their earlier hashes. Repacking the extraction reproduced the ZIP byte for byte.

The edition has 137 pages and 862 URL annotations, including 730 project links. All 626 linked Lean declarations match the named lines across 314 file revisions. Counts include split links. External site availability is outside the link check.

## Questions at every node

[How many binding links must a reduction test retain?](../output/pdf/unary.pdf) is the nineteenth manuscript. [Source](../paper/unary.tex) · [Independent review](../reviews/unary.md) · [Research record](../research/approaches/A019.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/144)

All ten pages were rendered and inspected individually. A second build from a clean extraction reproduced the layout text, URL sequence and 72 dpi images. The final log had no unresolved references or citations, missing glyphs, overfull boxes or underfull boxes. All eighteen earlier manuscripts and PDFs, the build script, instructions and license are unchanged. The extracted sources reproduced the ZIP byte for byte.

The edition has 130 pages and 807 URL annotations, including 680 project links. All 590 linked Lean declaration names match their target lines across 303 distinct file revisions. Counts include split links. The check does not certify external site availability.

## One closed redex

[One redex suffices for stratified typability](../output/pdf/short.pdf) is the eighteenth manuscript. [Source](../paper/short.tex) · [Independent review](../reviews/short.md) · [Research record](../research/approaches/A018.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/138)

The seven pages were rendered and inspected individually. The offline rebuild from a clean extraction matched the published layout text, URL sequence and 72 dpi images. The final log had no unresolved citation or reference, missing glyph, overfull box or underfull box. All seventeen earlier sources and PDFs, the package script, instructions and license are unchanged. The extracted sources reproduced the archive byte for byte.

There are 120 pages and 744 URL annotations. Of these 624 target repository files. All 543 linked Lean declaration names match their lines across 284 file revisions. These counts include split links. The repository check does not certify external site availability.

## First-argument descent

The [new article](../output/pdf/descent.pdf) brings the package to seventeen papers. [Source](../paper/descent.tex) · [Independent review](../reviews/descent.md) · [Research record](../research/approaches/A017.md) · [Release](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/134)

We built it again from a clean extraction of the complete ZIP and compared the seven pages, layout text, URL sequence and 72 dpi page renders. We inspected all seven pages. The final TeX log had none of the warnings checked by the builder. The original sixteen source and PDF hashes, package script, instructions and license are unchanged. Repacking reproduced the new ZIP byte for byte. The catalogue now contains 113 pages, 695 URL annotations and 508 declaration links. We checked all 508 names against their pinned source lines, with 271 distinct file revisions.

## Build and compare

With Python 3.11+ and Tectonic 0.17.0, run `python3 scripts/build_papers.py` in the root or in the extracted [source ZIP](../output/tlca14-latex.zip). The builder compiles serially. Use `--offline` with cached resources. Use `--package` to build just the ZIP.

The following repeats the comparison with Poppler. Run from a clean checkout, with resources cached. The PDF file hashes identify the copies published here. The rebuild compares observable content because timestamps and PDF metadata may change.

```sh
set -e
temp=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-14-publication.XXXXXXXX")
python3 -m zipfile -e output/tlca14-latex.zip "$temp"
(cd "$temp" && python3 scripts/build_papers.py --offline)
python3 - "$temp" <<'PY'
from pathlib import Path
from subprocess import check_output as run
import hashlib, json, sys
root = Path(sys.argv[1])
manifest = json.loads(Path("results/publication.json").read_text())
digest = lambda data: hashlib.sha256(data).hexdigest()
assert digest(Path(manifest["archive"]).read_bytes()) == manifest["archive_sha256"]
for entry in manifest["papers"]:
    src, pdf = (Path(entry[k]) for k in ("source", "pdf"))
    assert (root / src).read_bytes() == src.read_bytes()
    assert digest(src.read_bytes()) == entry["tex_sha256"]
    assert digest(pdf.read_bytes()) == entry["pdf_sha256"]
    def read(p):
        pages = next(line for line in run(["pdfinfo", p]).splitlines()
                     if line.startswith(b"Pages:"))
        urls = [line.split()[-1] for line in run(["pdfinfo", "-url", p]).splitlines()[1:]
                if line.strip()]
        return (int(pages.split()[1]), run(["pdftotext", "-layout", p, "-"]),
                urls, digest(run(["pdftoppm", "-r", "72", p])))
    data = read(pdf)
    assert data == read(root / pdf)
    assert (data[0], len(data[2])) == (entry["pages"], entry["urls"])
    print(src, data[0], data[3])
PY
```

## Checks for the initial sixteen articles

- We built the complete catalogue from a clean package on macOS with Python 3.12.5 and Tectonic 0.17.0. Following the final edits to the columns and operations papers, we rebuilt those two again from a new extraction. The other fourteen sources, the script and their checked PDFs matched the previous build byte for byte. Repacking the extracted sources gave the same archive on this toolchain.
- All 106 pages matched the distributed copies by text, external URL sequence and 72 dpi page renders with Poppler 26.11.0. We inspected the render of each page and rechecked changed pages. No final log reported an unresolved citation, reference, missing glyph, overfull box or underfull box.
- We compared every source and PDF with its predecessor. The PDF files retain every distinct prior URL target. Across 652 URL annotations (including split links), 540 target repository blobs. We checked their revisions, paths and line ranges. The 478 declaration links name declarations at the indicated lines, checked against 261 distinct source snapshots. Other annotations include bibliography and project links. This comparison does not certify the availability of every third-party site.
- We updated current references by subject and page. Historical reviews with page-specific links now point to the earlier edition. [Independent readers](../reviews/publication.md) checked readability, mathematical scope, examples and the correspondence of selected results to Lean.

The [earlier archive report](archive.md) describes a different revision. Individual articles retain their scope and proof revisions, so the reader can distinguish earlier results from later improvements.

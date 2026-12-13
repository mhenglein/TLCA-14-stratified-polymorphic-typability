# Two shared calls

13 December 2026 · A014, C039, C040 and Q002 · [Proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/3e3ec9dbf699495b275291c19e97e8596a11844e) · [Four-page draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/4ddcd3ebd008e41bea7c3aef028a3b70ea04b5a6/paper/columns.tex) · [Revised reading copy](../output/pdf/columns.pdf)

## Independent readers

These are independent Codex readings transcribed by the integrator. Both used the displayed TLCA definition. Neither ran a build, wrote to the repository or consulted the other reader. These checks carry no outside endorsement.

### First reading before Lean

[Reader 118](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/118) read only the original question and draft before recording a first reconstruction. The reader recovered the one redex, the two calls and their lengths, the simultaneous input, and the two different ways to type the positive cases. They checked k = 0, k = 1 at orders two and three, and the position of m in the hypothesis. Comparing answers must precede the final application. They stressed that the paper covers a restricted family.

The reader questioned whether pruning kept the same type for all three proofs, whether earlier binders or quantifiers inside the domain could change it, and whether D alone was supposed to yield the contradiction. On checking Lean they found the missing details in [normalization](../formal/FrontierResearch/Normalize.lean#L117), [the slot invariant](../formal/FrontierResearch/ColumnDomain.lean#L59), [restoration](../formal/FrontierResearch/ColumnShare.lean#L77) and the [simultaneous obstruction](../formal/FrontierResearch/Uniform.lean#L162). The revised appendix states those obligations explicitly and gives the positive typing of D.

**Correction to the detector.** The reader objected to “change the rows in any way”. Replacing entries by arbitrary untyped terms would allow injecting a failing term into a disagreeing column. This invalidates the later-test argument. Page 4 and [C040](../research/claims/C040.md) now specify the same two entries, the same width and an unchanged selector. This is exactly the [Lean domain](../formal/FrontierResearch/ColumnLimitRows.lean). [Mix](../formal/FrontierResearch/ColumnLimit.lean#L8) relates only two such rows. The reader checked isolation of the right predicate, the injection of h positions and the matching h tests. Their pending-file observations concerned the unfinished integration tree. The final check includes this review and the regenerated index.

### Source and declaration audit

[Reader 117](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/117) independently inspected [the TLCA page](https://tlca.di.unito.it/opltlca/opltlcasu21.html), Syntax, the Column modules and their dependencies. They confirmed the rule on the body, the actual min(k+1,n) bound, the n = 2 positive and negative controls, the threshold at three, and the first reduct at zero. They found no mathematical counterexample or source mismatch within this scope. The original claim at level one is separate. [Source comparison](../sources/README.md)

They highlighted three limits. The normal-answer relation is existential. The [unique reduction chains](../formal/FrontierResearch/ColumnRun.lean#L95) justify running it only here. The later test in Lean is a predicate on the term then handed to it. It can include any further process sound on that term, with no memory of the original pair. One application of Mix suffices for an arbitrary sequence because the implications compose. Finally [distinguish](../formal/FrontierResearch/ColumnLimitExact.lean#L38) proves injectivity. The count of 2ʰ messages is its elementary counting consequence. It gives no running-time or encoding theorem.

## Checks and remaining question

The integrator ran the [clean check](../results/columns-check.json) and [fresh replay](../results/columns-formal.txt) at the proof revision. Infrastructure, E001, formal and gate all passed. E002 was outside the acceptance schedule. The audit covered 1,391 declarations and 188 modules with Lean 4.33.1. The documentation changes leave the checked Lean files unchanged. Paper anchors were checked against that revision. [Release log and remote evidence](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/116)

Verdict for both claims within their stated hypotheses is PASS. No reader accepted this as a solution of [Q002](../research/questions/Q002.md). The relation between arbitrary entries remains open.

# Checking the arity law and the transformation

13 December 2026 · [Issue 41](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/41). Independent internal Codex readings summarized by the integrator. No external endorsement or priority claim.

## What the checks cover

The local law uses k = m−1, while the transformation uses k = n−2. The projection first j takes j+1 arguments. Consequently the translated program uses first (n−1), as required. Its inner call of q receives the body, the retained call and n−2 identities. Each substituted p receives its input and n−1 identities. Free names at a selected redex may refer to binders in its context.

The first [proof checkout](../results/relay-check.json) includes the isolated four implications. Its [kernel log](../results/relay-formal.txt) records 539 exact audits across 61 proof modules. The [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/adc07bd4213c232f0e2f297b18577d081a667f11) includes the total transformation and both controls. Its [receipt](../results/only-check.json) records 45 infrastructure tests, E001 and [574 audits with fresh kernel replay](../results/only-formal.txt) across 63 proof modules. These builds were run by the integrator. The paper and ledger updates followed the second proof snapshot.

## Mathematical reader

The first reader worked from the TLCA display and the ordinary paper without Lean. They found no direct counterexample and asked for four justifications. The paper now explains how detour cancellation keeps the application domain common, why specializations do not unlock a first domain at n ≤ m, why different copies can be given different input types above m without altering earlier level checks, and how substituting the producer proof extracts A from the additional call. The proof relies on the earlier [normalization](../formal/FrontierResearch/Normalize.lean#L117) and [projection](../formal/FrontierResearch/Return.lean#L126) lemmas. It is not a fresh derivation of those two theorems from scratch. The reader also independently observed the failure of the printed order-one converse, witnessed by I I.

For the appendix the reader reconstructed the conversion of the erasing application, its common beta outcome and the structural induction. Their suggested inverse appealed to preservation with a fixed context and result type. The audited [step theorem](../formal/FrontierResearch/Contract.lean#L69) preserves existence of a typing. The proof in [dropBack](../formal/FrontierResearch/Drop.lean#L130) instead keeps the same normalized local result type by placing the entire right side inside the eraser. Only once the context has been put back does it reduce the projected term to Y. We make no fixed-judgment claim.

The reader appended a proposed explanation in the read-only component checkout. The integrator checked that only that addition was present, removed the draft from that checkout and confirmed the exact clean state of [04f4d62](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/04f4d62da42c81419130a37700c357d42b8ffeee). No Lean edit or publication resulted from that write.

## Source and Lean reader

A separate reader checked [420189d](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/420189daf803422a9fea1f2f931513a8288ff444) against the [primary display](https://tlca.di.unito.it/opltlca/opltlcasu21.html). They matched Ty.level and Deriv.inst to the level of the quantified variable in the body. They confirmed both arity ranges, erasure, open inputs, intervening binders, common contexts, the execution path and the controls. They reported no counterexample.

For [04f4d62](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/04f4d62da42c81419130a37700c357d42b8ffeee) they checked both directions of the extra eraser rule, the grammar of SameAt, the beta paths in Convertible and the restriction proved by restrict. Two caveats matter. Context.fill intentionally lets an outer lambda bind a variable free at the selected occurrence. The local insertions themselves avoid capture. Also Fixed concerns only redexes present in the output syntax. It gives no restriction on every future reduct or on extra redexes in the surrounding context. Page 1 names the context convention and page 5 states the initial restriction explicitly. The reader did not claim an independent operational membership classifier.

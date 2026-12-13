# Checks of the binding and reduction theorems

13 December 2026 · [Proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/ae4d748f4e7357f166052dbf28846bf088f17e29) · [Manuscript](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/60349a4e8589c1873e6cd6a82c917f75be7d18e6) · [C037](../research/claims/C037.md) · [C038](../research/claims/C038.md)

These are separate Codex readings. No outside peer review or priority claim.

## [First reader](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/109)

Before seeing Lean, the README, source notes or other reviews, the reader used the [original statement](https://tlca.di.unito.it/opltlca/opltlcasu21.html) and the four-page draft (SHA-256 `cf9d9e4948b44168ed87a86ea1092a4ae053a603c48fa7c305c81753729a6c12`). The reader reconstructed the order-two example, the general m threshold, the identity-context converse and the missed-copy argument. They judged the result relative to an observation model and challenged the following points.

1. **Which redex matters?** The initial reading mistakenly attributed the lower bound to P₂ P₂. Its two copies can have different simple types. [Page 2](../output/pdf/binding.pdf#page=2) now exhibits those types. The obstruction occurs one step earlier at D P₂. The reader confirmed the correction.
2. **Arbitrary projection types.** The first draft relied too heavily on links to the exchange theorem. [Page 3](../output/pdf/binding.pdf#page=3) now handles every derived projection type, including quantifiers inside the first domain. It explains the normalized arrow premise, the common context, the exact exchange of proofs, both projection bounds and the positive construction. There is one opening of the head f to an arrow taking two arguments.
3. **Substitution.** The reader objected that replacing a free atom with a long arrow could raise the level of an unrelated binder. The [absence clause](../research/problem.md) settles this. A type T without free b has level zero for b. Hence T → b gives level two even if T is arbitrarily deep. See [subLevel](../formal/FrontierResearch/Replace.lean#L69) under proper substitutions, [normalization](../formal/FrontierResearch/Normalize.lean#L117) and [the arrow count](../formal/FrontierResearch/Rigidity.lean#L145). After rechecking, the reader withdrew this objection. The paper now states the calculation.
4. **Observation and queries.** The expanded proof defines the hole grammar, the scope of free variables, guarded contexts, substitution and exact global endpoints. It separates the Lean certificate theorem from the deterministic transcript argument. The reader's caution about exact queries applies to inspecting arbitrary subterms or later states. The theorem itself allows reading a complete binder-use list or variable index at a single input address.
5. **Scope.** The note alone supplies no positive decision procedure for the TLCA problem. The positive result remains [C034](../research/claims/C034.md). The stronger request for a simpler method with exact binding links is [open](../research/questions/Q002.md).

## [Independent rule and proof audit](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/110)

The second reader compared the TLCA source with the Lean definitions, all six new modules and their relevant dependencies, then checked the five-page paper at [60349a4](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/60349a4e8589c1873e6cd6a82c917f75be7d18e6). They confirmed the elimination test on the quantified body, the absence convention, the ordinary redex control, the two receiver lemmas and the projection threshold. They found no missing premise in [separate](../formal/FrontierResearch/BindingLimit.lean#L33), [boundary](../formal/FrontierResearch/BindingLimit.lean#L94) or [queryLowerBound](../formal/FrontierResearch/BindingLimit.lean#L130), and accepted the cancellation explanation and the P₂ P₂ example.

The reader insisted on strong beta steps, including discarded arguments and steps under lambdas. The [opening page](../output/pdf/binding.pdf#page=1) and the [context proof](../output/pdf/binding.pdf#page=4) specify that. They also warned against treating the result as a lower bound for unrestricted tests, randomization, extracting subterms, reading arbitrary reducts or inspecting all binding links directly.

## Resolution

Both readers agree on the model limit. To be precise about the single-site objection, the Lean theorem quantifies over every list of fewer than r input addresses. This includes any fixed batch counted by its number of sites, and each site can return an exact link. One operation returning a whole subterm, or a batch at unit cost, exceeds the model. A separate transcript argument covers deterministic adaptation. No assertion about randomized bounded-error complexity follows.

The [verification record](../notes/binding.md) covers the exact imported axiom sets, clean clone and replay. The proof scope remains the TLCA display. We made no change to the approved problem or the 1994 journal comparison. No remaining mathematical dissent within the stated scope was reported.

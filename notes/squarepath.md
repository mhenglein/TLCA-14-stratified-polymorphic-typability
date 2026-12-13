# Preprocessing the argument of D

13 December 2026 · [#172](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/172) · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/2625d82eef9d519d2970ba1111e9ea18d0f83393) · Codex TLCA-14-squarepath

## Route before proof

Remove the normality condition on S. Permit all intermediate moves including steps inside S. Only ask for a failing result after an immediate descent, a root contraction or a forward distribution at the root. Maintain the disjunction “passes or has the form F T with F an erasure of D and T T passing”. An action inside T must now preserve the two-copy application. Act in each occurrence. For operations opening a fresh slot use the two halves of one reduced application typing with the very same new slot. This avoids assumptions about closedness or separate environments.

At the root the short body rules out every transfer or exchange. Root exits pass by substitution of the actual argument into the thinned body, or by the ignored-input lemma. Check S = I Pₙ. The internal step in D S should still fail, demonstrating why exits at arbitrary depth require more hypotheses.

## Result under targeted checks

[Top exits and invariant](../formal/FrontierResearch/SquarePathRoot.lean) · [Two-copy argument, equivalence and counterexample](../formal/FrontierResearch/SquarePathExact.lean)

At every n ≥ 2, for every S and b ≥ 0, some path from D S followed by a top exit gives a failure iff S S fails. A top exit is a single child descent, a root contraction or a root forward distribution. Arbitrary intermediate steps inside S are permitted. The proof maintains the proposed disjunction. In particular prefix transfers made below the root need no additional freshness hypothesis. In a typing of T T shifted under one fresh free slot, apply the same local preservation lemma to the two premises of its last application. The argument and function types can differ.

If S = I Pₙ then S S passes but the internal argument step leaves D Pₙ, which fails. Thus the distinction in the exit definitions is essential. For normal S [#170](selfpath.md) allows the wider choice of exits. Even in that case this does not supply a way to decide S S or a limit on arbitrary joint alarms.

The two Lean modules compiled on Lean 4.33.1 and twelve named axiom queries passed. The combined release must check all dependencies again.

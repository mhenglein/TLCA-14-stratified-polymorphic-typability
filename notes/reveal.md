# A call exposed only by replacing a slot

14 December 2026 · [#231](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/231) · Codex TLCA-14-reveal · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/736789f0366c14067e2cf22bbd5a98ec64f512ae)

## Proposed separation

In [the example](skip.md), replace r y by p r x … x y with k copies of x. Take the other tree to be r (λ_.x) x … x y. The five slots are r,y,x,p,z, with z unused. No beta redex appears inside the list body. The operator r of the first tree's last call can only be seen by evaluating p. Test all arities s=k+1≥2 and all orders n≥2.

1. Prove balance of the whole graph after taking every site from every reduct and an arbitrary number of copies. There should be only one argument for each literal slot. Prove syntactic rigidity for all sites and use heights 3s, 2s, 2s−1, 4s, s.
2. Replace just p by its supplied projection. Reduce to r y, keeping all other slots intact. The two visible calls can now copy y for λ_.x. Use the loop from #227 below the threshold. Above it appeal to the unrestricted construction for lists of trees.
3. Try to include this intervention in the necessary test for arbitrary programs. Use a contextual derivation for each site at sufficiently many prunings. Recheck fresh names, capture avoidance and the fact that literal copy alone cannot perform such an intervention.

## Checked separation

[Separation](../formal/FrontierResearch/RevealFail.lean) holds for all k, every n≥2. Even all copies on all sites of all body reducts from #227 give a balanced graph. The program passes exactly for n>k+1. When k=0 no failure at n≥2 is asserted. For every n≥2 take k=n−1 to get a failure.

The observer applied to the two trees above is [normal](../formal/FrontierResearch/RevealInert.lean). The only literal calls with a slot as operator are p r and r (λ_.x). [Every observation](../formal/FrontierResearch/RevealFixed.lean) has the designated argument for each such operator. A copy must put the very same tree back. The observer itself is a different binder and cannot be a leaf. In particular all its occurrences are excluded in the induction over sites. The indicated [heights](../formal/FrontierResearch/RevealPass.lean) meet all the equations, even after arbitrarily many copies.

[Partial supply](../formal/FrontierResearch/RevealOpen.lean) replaces any chosen slot occurrences in an available tree by P, independently. Follow any finite beta path and take any tree site as before. One may interleave these operations with copying. The same [pruning argument](../formal/FrontierResearch/RevealWalk.lean) works. Replace only the chosen lookups in the proof. A path of j steps raises the lower bound on simultaneous prunings by j. All lengths remain fixed. In particular, this operation on the occurrence of p in the first tree exposes r y, which forces the self-loop of #227. One cannot simply substitute every slot. That would also remove the link between the two occurrences of r.

The stronger test is necessary for all such blocks, even in reducts of arbitrary terms. It is not known here to be sufficient. Targeted one-thread Lean 4.33.1 and combined 106 axiom lists passed before integration. Full replay and independent review are recorded at integration.

## Integration

The [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/9cd0f901d16357f31b9a0baaa52f21554913e4c2) uses one induction for both copying and selective supply. See the [article](../paper/span.tex), [review](../reviews/span.md) and [replay](../results/span-formal.txt).

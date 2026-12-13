# Review of one-use contraction and its limit

13 December 2026. Two independent internal Codex readers for [issue 29](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/29) worked read only. They reviewed the arguments and scoped statements separately, then compared the two pages at [4b7e112](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/4b7e1129547857543ad130dc036f3dcbb84d8b97/output/pdf/single.pdf).

## The direct positions

The first reader checked [444a93d](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/444a93d2d88f6f95e3f1f54ea3446b67a4228988) for open substitution, shifting, freshness, all strong addresses and the exact shape of the path to the occurrence. The reader found the proof on page 1 consistent with both implications. External pending arguments may be arbitrary. Inside the redex body, a descent into a proper part of an argument such as the x in f (x v) lies outside the theorem. So does x under another lambda. There is no claim that every step outside those direct positions changes membership.

The reader objected that the component alone lacked imports and exact named audits. [412988f](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/412988f545bdecbb88ed9699b968a7938da5fb18) adds them. The [fresh checkout](../results/step-check.json) passed 45 infrastructure tests, E001 and 374 audits across 49 replayed modules. See the [formal log](../results/step-formal.txt). The readers did not perform separate builds.

## The buried occurrence

The second reader checked [ed41e89](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/ed41e89bd65a270561c9869e1cb8f19d9f2934ea) against the displayed level rule. In λa.f (x a) the three indices are 2, 1 and 0. The occurrence count refers to the outer x. The chosen contraction is at the root, or under λf in the closed example. The reader reconstructed both threshold arguments and tested m = 1, 2 and 3. No mathematical counterexample emerged.

The reader requested a distinction between first-domain width and total arrow count, and between the context freshness conclusion of inherits and a fact specifically about X. The stronger fact for X follows directly from the last conjunct of [lockedUse](../formal/FrontierResearch/Rigidity.lean#L145), applied to x before reasoning about the abstraction. The [revision](../paper/single.tex) cites that step explicitly. It names the instantiation of f and distinguishes the fixed ignored inputs in the ordinary proof from the independently quantified ones in Lean. The integrator checked the revised page image, the two-page count and all 13 declaration targets.

This is a counterexample to unrestricted one-use reversal. It does not show that an operational characterization using more information is impossible.

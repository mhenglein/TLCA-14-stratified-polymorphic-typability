# Two copied arguments and a used first parameter

[Attempt #168](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/168) depends on [prefix transfer](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/6d1e65f77a8c737441a39aedba4aa4488572655b). This is the proof plan. Keep the theorem claims separate until checked.

Take W_k = λz a z₁…zₖ t.a (t z). Use the short call p I U_M and long call p I V I^k I under λp, with the short call supplied to the long one. Set k = n−1 for n ≥ 2. Target an equivalence with arbitrary M by transferring **two** arguments and computing the left branch. For the other direction share one type of W_k. The first β step should always pass at one, even if M fails.

For a negative control, break z's sole link and try to derive the result independently of M. Show that any erasure making that parameter unused can also be obtained after the link is broken. Combine with collapse to test the old actions even with a forward use of distribution and any sound rejection after it. Check proper operands, free slots, threshold two and the loop. This cannot settle unrestricted tests of the two operands or inverse moves.

## General case

The same construction works with j ≥ 0 additional *used* parameters after the first. Each one acts on the accumulated value, so the argument of t becomes hⱼ (… (h₁ z) …). Apply I to each of these positions on both calls. Share one type X for the accumulator. Each extra parameter has type X → X. At a broken link choose X = ⊥. This permits the payload and dummy to agree even when M fails. At an intact link use X = P, the identity scheme. After ordinary contraction only, give t on the right an independent type P → ⊥. All of this works with n ≥ 2 and n ≤ k + 1. Use #167 to copy j + 2 inputs at once.

The separate bounded test should allow arbitrarily many prefix moves copying at most j+1 inputs. Every prefix shorter than the distinguishing input is identical on the original two calls. Show that this remains true up to erasures by induction on the two positions. Check forward distribution at any depth using normality on both sides. No step-count, computation-time or unrestricted decision claim.

## Targeted result on 13 December 2026

[Construction](../formal/FrontierResearch/UsedForm.lean) · [Run](../formal/FrontierResearch/UsedRun.lean) · [Types](../formal/FrontierResearch/UsedType.lean) · [Two implications and controls](../formal/FrontierResearch/UsedExact.lean)

All four modules compiled locally on Lean 4.33.1. Queries of all 25 theorem axiom sets found only permitted dependencies. See the dedicated release for independent review, a fresh replay and the formal statement of the limit on earlier moves.

- For every j ≥ 0, k ≥ 0 and 2 ≤ n ≤ k+1, exactAt equates membership of the closed program with membership of M. Its operand uses z and every h exactly once. The forward direction copies j+2 inputs and then uses only ordinary reductions, reaching a term with M literally inside. The reverse shares the scheme with accumulator and marker both P. The n ≥ 2 restriction matters when opening the identity and discarded-input schemes.
- For any j,k the unique first contraction gives a term typable at one. Give the last function on the right type P → ⊥. On the left use P → P and give V's second binder the whole right-hand type. They no longer have to agree. With the first link broken, a shared type with accumulator and marker both ⊥ works at every n ≥ 2. The proof of lost shows any erasure leaving the leading parameter unused is obtainable after this change too.
- At order two and k = 1, an open variable at index 4 passes. The image of D D fails and its broken version passes. These are unbounded in j. No exact spectrum is asserted above k+1. A complete criterion on arbitrary inputs remains open.

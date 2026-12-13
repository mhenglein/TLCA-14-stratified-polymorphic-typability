# TLCA 14. What determines a term’s least order?

[Four-page paper](output/pdf/operations.pdf) · [Two-page note on one use](output/pdf/single.pdf) · [Structural paper](output/pdf/walks.pdf) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) · [Lean guide](formal/README.md) · [Reproduce](docs/reproduction.md)

**The general operational question remains open here.** The results below describe specific reductions. A separate [verified colouring test](research/claims/C010.md) decides membership for every order and term. Its colours retain information about quantifier operations.

## The same steps can cost different amounts

Let D = λx.x x, P = λu v.u and Z = λv.P. Each computation has exactly two steps, both at the root, with the same final term.

| Computation | Leading lambdas in the input to D | Leading lambdas in Z | Least order |
| --- | ---: | ---: | ---: |
| D P → P P → Z | 2 | 3 | 3 |
| D (λy.Z) → (λy.Z) (λy.Z) → Z | 4 | 3 | 2 |

For any D A → A A → Z with two root steps and Z normal, count leading lambdas up to the first variable or application. If the count falls from A to Z, the least order is **two**. Otherwise it is **one plus the count in A**. The [proof](formal/FrontierResearch/Passive.lean#L99) includes open terms. The gap between terms with identical addresses and final result is [unbounded](research/claims/C008.md).

If A is a normal abstraction, [order two](formal/FrontierResearch/Active.lean#L138) has a further test. Reject if the root contraction of A A leaves any redex. Otherwise use the two counts.

## Longer runs

Let Eₖ = λx.λz₁…zₖ.x z₁ … zₖ. For every k ≥ 0, the [least order](formal/FrontierResearch/Eta.lean#L129) of D Eₖ is k+2. Independently, [every maximal reduction](formal/FrontierResearch/Maximal.lean#L61) ends at Eₖ after k+2 steps. Equality with length is special to this family.

The [lower bound](formal/FrontierResearch/Spine.lean#L255) holds for arbitrary terms in the k argument positions and any outer body containing the shared self-call. The upper bound uses the arguments of Eₖ in order. The missing step is to explain when all calls to a shared input can succeed together, including calls with more arguments waiting.

## When can a step be reversed?

A [direct use](research/claims/C014.md) as the head or one whole argument of a call preserves the exact orders in any context. This fails when the use is buried inside another argument. For Pₘ = λx₁…xₘ.x₁, the step below uses x exactly once.

    (λx.D (λa.f (x a))) Pₘ   →   D (λa.f (Pₘ a))

The least order falls from **m+1 to two**, even after binding f to close both terms. The [two-page proof](output/pdf/single.pdf) explains why. [Lean checks](formal/FrontierResearch/Buried.lean#L142) both thresholds and the step. This bounds what we may infer by reversing reductions.

## A separate structural theorem

For fixed n put a letter from a [finite alphabet](formal/FrontierResearch/Alphabet.lean#L57) on each syntax node. Follow the fixed links of the coloured syntax. Reject a clash, a cycle, a forbidden mark or an escaping reference. [C007](research/claims/C007.md) proves that some colouring passes exactly when the term belongs. [C011](research/claims/C011.md) reduces both list length and path height to two at order two. [C012](research/claims/C012.md) permits identifying all free names at positive orders.

Lean checks [one witness](formal/FrontierResearch/Decide.lean#L35) and proves [the decision correct](formal/FrontierResearch/Decide.lean#L48). Exhaustive search can be impractical. The separate [nine-list proof](notes/order-two.md) and [Python experiment](experiments/order_two.py) use a smaller order-two alphabet. Lean uses the uniform one.

## Verification

With Python 3.11 or later, Lake and Lean 4.33.1, run this from the repository root.

```sh
python3 scripts/check_formal.py
```

For compiled examples run `cd formal && lake exe check-colours`. No example result is used by the proofs. See the [proof receipt](results/step-check.json), [kernel log](results/step-formal.txt), [operational review](reviews/operations.md), [one-use review](reviews/contractions.md) and [checker review](reviews/checker.md).

All results use the [displayed TLCA rule](research/problem.md). The [source notes](sources/README.md) discuss the order-one discrepancy and the limits of comparison with the 1994 article. No priority or external endorsement is claimed.

[Current work](STATE.md) · [Claim index](research/INDEX.md) · [Earlier projection proof](output/pdf/projections.pdf)

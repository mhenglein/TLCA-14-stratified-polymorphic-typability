# TLCA 14. A terminating test for stratified typability

[Early rejection and smaller bound](output/pdf/early.pdf) · [Stopping proof](output/pdf/cutoff.pdf) · [Machine rules](output/pdf/contact.pdf) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) · [Lean theorem](formal/FrontierResearch/ContactEarlyExact.lean#L30) · [Run the test](docs/reproduction.md) · [Review](reviews/early.md)

Let I = λz.z and D = λx.x x. Both D I and D (λa b.a) normalize. **D I needs order two. D (λa b.a) needs three.** The two uses of x must agree on how to copy the input and return of the same call.

**For every n ≥ 2 and every finite lambda term M, [Early.verdict n M](formal/FrontierResearch/ContactEarly.lean#L17) terminates and returns true exactly when M is typable at n.** This covers open terms and also works at order one under the [displayed rule](research/problem.md). The machine needs only n and M.

## When to stop

The [new test](research/claims/C031.md) rejects D (λa b.a) at order two before starting a search. It also rejects Ω = D D and (λw.I) Ω at every positive order. The latter returns I immediately, but the argument still needs a type.

It checks the original term and at most one leftmost beta step for [a contradiction](research/claims/C030.md) or a sharing obstruction. A miss is inconclusive. For example, (I (I D)) D needs two steps to expose the loop. The fallback runs the contact machine on the **original term** with increasing budgets up to a [proved limit](research/claims/C029.md).

| At order two | [Previous limit](research/claims/C028.md) | [New limit](formal/FrontierResearch/ContactTight.lean) | Actual outcome |
| --- | --- | --- | --- |
| I I | 6 + 80 · 48^90 | 6 + 25 · 48^7 | Accept at ten |
| D (λa b.a) | 9 + 128 · 48^144 | 9 + 43 · 48^13 | Reject before computing the limit |

Lean proves the bound is [strictly smaller for every input](formal/FrontierResearch/ContactTightCompare.lean#L28). It can still be enormous. The [isolated proof](notes/early.md) builds with the graph and colouring files absent.

## What runs

Start with M and an empty board. Each redex runs its argument once at a shared address. Run the pending jobs, including bodies under lambdas and discarded inputs. For each call keep its input and return linked by a common table. At order two there are two private keys per call. The first message that can act goes next. The source fixes every forward reply. Only when an answer arrives before the source speaks can the test need to try several routes. It checks all of them. A branch succeeds if the messages settle, call paths end and no private key is visible too deep.

Try [22 executable checks](formal/EarlyExamples.lean) with Lean 4.33.1. The [driver alone](results/early-isolation.txt) runs with no types, derivations, colours or game policy in scope.

```sh
(cd formal && lake build FrontierResearch.ContactEarly && lake env lean --run EarlyExamples.lean)
```

[The earlier capped search](results/cutoff-run.txt) accepts D I at two. [The older budget tests](results/contact-walk.txt) show that 53 suffices. A separate [48-step execution](results/contact-run.txt) uses another schedule. At steps 16 and 29 the two sides of one call redirect to the same address. Change only the last choice at step 43 and a protected token becomes visible. Run `python3 scripts/contact_example.py` to see the difference.

[One successful run](research/claims/C024.md) also guarantees [one strategy against all schedules](research/claims/C026.md). That strategy permits lookahead. The executable test needs no such strategy. This is an extended machine. It can see uncalled binding links that [ordinary observations can miss](research/claims/C018.md). The [earlier game](output/pdf/game.pdf) and [colouring theorem](output/pdf/walks.pdf) remain distinct milestones.

## One argument for every redex

At order two it suffices to handle programs in which every redex takes λa b.a. More generally let Pₙ = λx₁…xₙ.x₁. For each n ≥ 2, [a single transformation](formal/FrontierResearch/Only.lean#L164) sends any open or closed term to a beta-convertible program. Every redex present in the output takes Pₙ, even under binders. Membership at n agrees in every surrounding context. Further beta steps may create other redexes.

The proof uses a [rule for an arbitrary beta step](research/claims/C020.md). Given (λx.M) A, replace each x in M by a call to a fresh p on A followed by m−1 identities. Keep one additional call p A in an erased argument. Supply Pₘ for p.

- At m ≥ n the result has exactly the membership of the original redex.
- At m < n it has exactly the membership of the ordinary result M[x := A] with A retained as an erased argument.

The [four-page proof and appendix](output/pdf/sharing.pdf) give the complete construction. The outputs for D I and D Pₙ have the same restriction on redexes but differ in membership, where D = λx.x x and I = λz.z. The [new test](research/claims/C027.md) covers all these [restricted programs](research/claims/C021.md) as well as the original terms.

## Even testing in every context can miss the order

Consider P = λu v.u and L = λu v.v. The only difference is which binder supplies the last leaf. Put I = λz.z, D = λx.x x and E(A) = (λw.I) A. Use P and L as the input U below.

    W(U) = E(λf.E((λx.f (x U) (D (x L I))) P))

**W(P) needs order three. W(L) needs two.** Place them in any untyped context. At every step the constructor trees agree if we omit variable indices. Every possible strong beta step matches, including its address and every occurrence of its parameter in the body. All globally normal results agree exactly up to renaming bound variables.

The [proof](output/pdf/observation.pdf) and [Lean theorem](formal/FrontierResearch/Hidden.lean#L75) give such a pair at **every n ≥ 2**, of orders n+1 and two. This rules out [any classifier](formal/FrontierResearch/Hidden.lean#L83) invariant under these observations. It leaves room to inspect an uncalled binder or test a subterm separately.

One extra operation helps. In (λx.M) Pₘ with Pₘ = λx₁…xₘ.x₁, [exchange](research/claims/C016.md) the inputs to two disjoint calls x U and x V reached in M through applications alone. This preserves membership for all such terms exactly when n ≤ m. The order of operations matters. First reducing a receiver can expose two choices whose [joint cost](research/claims/C017.md) is unbounded even when both work independently at two.

Can we fix this by trying every combination? Give D the choice of I or Vₘ = λy.Pₘ through the two calls in [Tₘ](research/claims/C016.md). Each of the four applications I I, I Vₘ, Vₘ I and Vₘ Vₘ works at zero. D I and D Vₘ each work at two. Yet [the shared program](research/claims/C019.md) needs m+1. The [appendix](output/pdf/observation.pdf#page=5) also proves an arity law for arbitrary inputs. At fixed n ≥ 2, passing this test at any one arity m ≥ n implies passing it at all positive arities.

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

The [lower bound](formal/FrontierResearch/Spine.lean#L274) holds for arbitrary terms in the k argument positions and any outer body containing the shared self-call. The upper bound uses the arguments of Eₖ in order. The [contact rules](output/pdf/contact.pdf#page=3) keep the two sides of every copy linked even with more arguments waiting. See also the [self-application paper](output/pdf/operations.pdf).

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

For compiled examples run `cd formal && lake exe check-colours`. No example result is used by the proofs. See the [proof receipt](results/early-check.json), [kernel log](results/early-formal.txt), [early rejection review](reviews/early.md), [cutoff review](reviews/cutoff.md), [contact review](reviews/contact.md), [game review](reviews/game.md), [projection review](reviews/relay.md), [context review](reviews/observation.md), [exchange review](reviews/exchange.md), [joint-use review](reviews/uniform.md), [operational review](reviews/operations.md), [one-use review](reviews/contractions.md) and [checker review](reviews/checker.md).

All results use the [displayed TLCA rule](research/problem.md). The [source notes](sources/README.md) discuss the order-one discrepancy and the limits of comparison with the 1994 article. No priority or external endorsement is claimed.

[Current work](STATE.md) · [Claim index](research/INDEX.md) · [Earlier projection proof](output/pdf/projections.pdf)

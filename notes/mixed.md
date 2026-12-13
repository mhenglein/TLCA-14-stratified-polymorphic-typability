# Testing two inputs separately

13 December 2026 · [issue 36](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/36) · Codex TLCA-14-mixed · base b867ddb4171237c648256dc5ba1ea1c8ce3805a6

## Plan

At n ≤ m, membership of Tₘ(H,U,V) forces H U and H V. Test the converse. Put K = λu v.u, L = λu v.v, Fₘ = λp.D (p Pₘ), and Hₘ = λg.(g I Fₘ) (g I L). Hₘ K selects I I. Hₘ L selects Fₘ L. Both should work at order two by explicit construction. First reduce the receiver under the projection binder. Exchange the passive K with the second L in the two exposed calls. This should give a route to Fₘ I, which reduces to D Pₘ. Prove a threshold m+1 for the whole computation. The test requires explicit membership of both original premises and a valid switch before activating the two different choices.

## Result

The converse fails at every n ≥ 2. For m ≥ 1 let

    Fₘ = λp.D (p Pₘ)
    Hₘ = λg.(g I Fₘ) (g I L).

Both Hₘ K and Hₘ L work at order two. Yet Tₘ(Hₘ,K,L) has least order m+1. Here K is the first projection on two inputs and L the second. All inputs are closed. The [Lean theorem](../formal/FrontierResearch/Mixed.lean) uses k = m−1.

### The positive premises

Use S = ∀a.(a → a) and X = ∀a.(a → S). Give I the type S and L the type X. Then D accepts S and produces S by opening one copy at S. Fₘ has type X → S because p can accept the whole projection at its own type and produce S. None of these steps needs more than two.

For Hₘ K assign K the type S → X. Both calls select I at S. The second inputs Fₘ and L are ignored independently. Thus we can apply the first result to the second at order two. For Hₘ L assign L the type X. Each g I produces S. Opening it at the type of its second argument returns that argument with unchanged type. Thus the final application matches X → S against X. This proves both premises directly.

### The combined test

At n ≤ m, first contract the Hₘ redex in the body before supplying Pₘ to x. Write J(V) for x V followed by m−1 identities. The two arguments of f now read

    x K             (J(L) I Fₘ) (J(L) I L).

Exchange K with the first input of the second J. The new active expression is (J(L) I Fₘ) (J(K) I L). Both chosen calls are accessible without passing a binder. Supply Pₘ for x. The two J calls now return L and K respectively. Their applications select Fₘ and I. Hence we reach Fₘ I and then D Pₘ inside the active branch. Preservation by beta and [exchange](exchange.md) would force this last term to belong at n, contradicting the projection bound.

At n ≥ m+1 the independent-input theorem applies because K belongs and Hₘ L belongs. For m = 1 the cost is two. Taking m = n gives the failure at every requested order. Checking the original two inputs separately misses the additional calls created by beta reduction. Completeness of any stronger dynamics remains open.

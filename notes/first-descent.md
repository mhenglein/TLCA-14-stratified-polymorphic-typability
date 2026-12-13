# Following a first argument under a lambda

13 December 2026 · [#132](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/132) · base 3ee9a141ae3969ebd442df989d0536824f3009d8 · Codex TLCA-14-descend

## Route before formalization

Suppose a redex has the shape (λp.M) (λf.N) and M contains p p. Inspect N with f distinguished. We can stop with cost zero, find any application of f at cost one, or find f (λg.U) and enter U with g distinguished, adding two. In each body search arbitrary subterms, including those under new binders, always following the same binding link. Hypothesis: each resulting cost c requires order at least c + 2. Close this obstruction under strong reduction and subterms.

The first domain B of a reduced proof of the argument has a free leftmost atom and left path length at most n−2. Otherwise the receiver cannot self-apply. Every use of f preserves that path and atom. In f (λg.U) the application accounts for one domain edge and the abstraction for another. The remaining path belongs to g. A fresh binder can never capture the atom already free in f's type. Check the proof for types with a leading prefix, and for a call in a discarded branch. A nested occurrence that uses a different variable must not count.

Separately, when the same argument must also work for I and λf.λx.N, show that x inherits the same leaf one arrow closer. A use x f or x x anywhere in N would require the opposite inequality. The goal is an order-independent obstruction, not only a failure at three. The low-order examples and the new bound must not reject λf.λx.f x or λf.λx.x in a shared use at three. Test x f with a selector short enough for independent instantiation.

The general [question](../research/questions/Q002.md) still requires both directions on arbitrary programs. No sufficiency is assumed for these obstructions.

## Result

[FirstDescent](../formal/FrontierResearch/FirstDescent.lean) proves the bound in the stated generality. The search need not find a call at cost zero. Entering a body increments the index for an existing binder. Only entering the first argument of a call changes which binder we track. The proof uses the typing rules and compression of quantifier steps. It uses neither the term-colouring theorem nor the auxiliary machine.

[FirstBlock](../formal/FrontierResearch/FirstBlock.lean) proves both exclusions and the stronger bound j + 3 ≤ n for searches of cost j starting at x. In particular, with D = λp.p p and V = λf.λx.x f, D V works at two. Sharing the input to D between I and V is impossible at every order. The [selector](../research/claims/C016.md) with k trailing identities therefore works exactly at n ≥ k+2, including k = 0. This uses the shared and independent cases of the earlier selector theorem. A call of x to itself is excluded for the same reason. These are necessary tests for arbitrary terms. A sharpness proof would need matching upper bounds.

The two modules built with Lean 4.33.1 and all 13 theorem axiom lists were inspected. The largest list was propext, Classical.choice and Quot.sound. Integration, clean replay and independent review have separate records.

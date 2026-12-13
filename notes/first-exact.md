# Sharpness on nested iterates

13 December 2026 · [#133](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/133) · base 2e296f263b9e4b34587b5150d72cd12aec7c0596 · Codex TLCA-14-nest

## Outline before the proof

Start with I at cost zero or λf.λx.f^r x at cost one, where r is any positive integer. From U at cost j form λf.λx.f^r U at cost j+2, with fresh f,x and positive r. The inner term is closed. Use the grammar of the bodies after the first binder, so that entering a nested abstraction means changing the binding link exactly where [the search](first-descent.md) changes it.

For any two such terms U and V at costs j and l, predict that [the selector experiment](../research/claims/C016.md) on D, U, V at width k works precisely when l+2 ≤ n and either k+2 ≤ n or j+2 ≤ n. No bound on any iteration count or on the difference of the two costs. Necessity should follow by self-application to each required entry. Prove sufficiency simultaneously at every greater height h. With W₀ = a and Wᵢ₊₁ = Wᵢ → Wᵢ each entry of cost at most h should have Wₕ₊₁. Generalize on a and use the two substitutions a and a → a to feed one copy to another at order h+2.

Test the different roles of U and V, adjacent orders, width zero, a non-unit count and the strict positivity condition. In particular r = 0 removes every call of f from a wrapper. Its unused binder should prevent the extra charge. This is a sharpness test for the bound, not an argument about arbitrary normal forms.

## Result

[FirstExact](../formal/FrontierResearch/FirstExact.lean) proves the prediction at **every** natural n. The selector width k counts trailing arguments. Its supplying projection has k+1 parameters. The new pair theorem uses no fixed identity entry. For two members of the grammar, the exact order of a common input to D is two plus the larger cost. Passing just one to D costs two plus its own cost.

The deepest occurrence is the innermost use of f on a whole lambda. Enter that lambda, then repeat. The proof of the upper bound works in an arbitrary surrounding context. If the height is h ≥ 2 the seed in a wrapper has type Wₕ₋₁ by the induction hypothesis at h−2. Each further use of f returns that same type. This makes the upper bound independent of the iteration counts.

The boundary theorem checks costs two and three side by side. Switching the entries at width zero changes the answer at order four. The zero numeral can pass to D at two. Labelling it a cost-one positive iterate would give the wrong answer. Each of the eleven theorem axiom lists is contained in propext, Classical.choice and Quot.sound. Targeted check from formal with Lean 4.33.1 used `lake build FrontierResearch.FirstExact`.

The proof needs the seed and the body to fit the same family of arrows. For instance the swapped input in [#132](first-descent.md) has zero cost at the outer slot yet can never share with I. No conclusion for arbitrary pairs follows.

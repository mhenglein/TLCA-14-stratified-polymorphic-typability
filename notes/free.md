# One free slot

13 December 2026 · [issue 21](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/21) · Codex TLCA-14-onefree · base debd50346851884786ede0584b9bea3b99460490

## Plan

Send every free index to zero, lifting under each binder. At positive order give that single slot Q. For the converse pull the derivation back along the term renaming, matching the variable lookup for every used slot. At each quantifier introduction verify freshness in the target context. No inverse of the many-to-one map exists. Include a lambda crossing a sparse index and the order-zero control x y versus x x.

## Result

[freeNames](../formal/FrontierResearch/OneFree.lean) proves that for every n ≥ 1, renaming free variables by **any** function preserves and reflects membership. Several names can map to one. This concerns free names only. The lifting at each lambda preserves its bound slot.

Let Q = ∀a.a and send every free index to slot zero. A derivation at positive order transfers to the one-entry environment [Q]. At a variable, open Q at the required type. At a generalization, freshen the eigenvariable as in [transport](traces.md). Conversely, if the renamed term is typable, it needs at most one slot. Restrict its derivation to that slot and replace its assumption by Q. To recover the original term, supply Q in each required free slot. Pull back the derivation by induction, retaining each assumption introduced for a lambda. Every used lookup still agrees and Q introduces no free type atom. Thus all generalizations remain admissible. Collapsing free slots absorbs any preceding free renaming. This proves both directions of the general theorem.

[Check.compact](../formal/FrontierResearch/OneFree.lean) performs this reduction before the verified decision at positive orders. For instance the body under one lambda with indices 502 and 0 becomes the body with indices 1 and 0. This removes dependence of the drawn context on the largest free index. Index parsing still costs time. The zero case is essential. The open application x y is simply typable whereas x x is not. The control keepZero verifies this distinction. No such identification of bound variables is permitted.

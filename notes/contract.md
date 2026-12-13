# Moving a single call across substitution

13 December 2026 · [issue 27](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/27) · Codex TLCA-14-contract · base b90cb554947d76ab4b8b5118883ae46f1a1fc120

## Plan

For all orders try to invert the contraction of (λx.x U₁ … Uₖ) A in every context, when the Uᵢ omit x. The terms may be open or reducible. Additional arguments may wait outside. For the forward direction derive substitution by simultaneously transporting free type atoms. Normalize before inverting an abstraction. Test propagation to an obstruction visible only after reduction, even in a discarded branch. For the inverse select the type of A at its single position. Generalization in the enclosing spine could capture one of its atoms. Use a reduced proof, where every intermediate function ends in an arrow and thus has no final generalization. Reapply the outer block after rebuilding the redex. Include k = 0, pending arguments, and a counterexample to replacing the one use by duplication.

## Result

Every finite strong beta prefix preserves membership at its original order. In particular if any subterm of a reachable term, under any binders, contains the forbidden redex in [C013](eta.md), the initial order was at least k+2. No final term is needed. See [Contract](../formal/FrontierResearch/Contract.lean).

First prove substitution. Simultaneously replace term slots by terms of their required types, allowing a map on free type atoms to choose a fresh name at generalization. Lift the term map under each lambda, using weakening. Specialization to the identity on atoms permits ordinary beta contraction. Normalize the original proof so that an abstraction with arrow type must come from the lambda rule. Its last block has no openings because it starts with an arrow and no closings because it ends with one. Substitute at a root contraction. Induction transports the result under every constructor and type rule. Iteration and taking subterms prove the observation claim. This argument establishes membership in the same order. Normalization may prune the original context and result.

The converse holds in every context if the single occurrence of x is the head or one complete argument of an application spine, including the empty spine. All other subterms omit x. In particular we may contract (λx.x U) F in ((λx.x U) F) V. Neither V nor U nor F needs to be normal. See [LinearHead](../formal/FrontierResearch/LinearHead.lean).

For the inverse normalize the derivation of the reduct. Restore the outer type rules after rebuilding the redex. The path to the chosen input follows left children of applications, with at most a single final turn to the right. Each intermediate function has an arrow type and therefore no final generalization. Peel off any openings. At the chosen position take its whole derivation and replace it by a variable at the same type, even if that type is quantified. Shift the unchanged arguments and functions over the new slot. Replay the openings, abstract and apply to the removed derivation. All surrounding term contexts preserve this construction. The test refers only to the position of an occurrence. It uses no labels supplied by a typing.

Dropping the restriction on duplication fails without bound. D Pₘ has least order m+1. Its immediate reduct Pₘ Pₘ works already at zero by choosing the outer projection's first assumption to match the second projection. A separate question is whether just one occurrence in a deeper position suffices.

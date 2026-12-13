# Redirecting a call before contraction

13 December 2026 · #152 · Codex TLCA-14-redirect · base d85dac8aea6cbcea584f376dc1b2d3d51c00b2ce · [Q002](../research/questions/Q002.md)

## Route before implementation

Suppose a binder p receives a term with at least n leading lambdas. Take two calls at p, one with first input A and one with n inputs B, C₁, …, Cₙ₋₁. Leave p bound as it was. Try replacing the second call by p A y … y with n−1 copies of a fresh variable y. Test the first version along application edges, without moving A over a binder. This would allow interventions even on a supplier that computes with its argument. We seek a necessary condition. Neither its converse nor completeness of a collection of such operations is assumed.

1. Compare two types after ignoring the domains of the first n arrows reached by following results. Keep all quantifiers between the arrows and the entire final result. A level-n opening at the root cannot change the retained part. Check n=1, no live root binder, arbitrary replacement, nested binders, and the exact depth where the terminal variable first becomes reachable.
2. In a reduced proof, the supplier's leading lambdas guarantee these arrows before either use. Open the outer quantifiers at the two uses of p. Relate the first results. Open matching inner binders with the same replacements. Their levels can differ but the reduced assumptions keep both legal.
3. Use y with assumption ∀a.a at each intervening domain. Rebuild the second call at its original result type. Preserve the surrounding derivation. Check scope under binders and generalization.
4. Test sharpness by dropping one leading lambda. Compare a passive and active input at a projection just above the threshold. Test returning an intervening input to see why the rule needs fresh arguments. Record any failed strengthening and the exact remaining question.

## Soundness checked on the component branch

[Step](../formal/FrontierResearch/RedirectStep.lean) works in arbitrary term contexts. At positive order n, choose m ≥ n and a redex (λp.t) s where s starts with at least m lambdas. Choose a call p A and a call p B₁ … Bₘ anywhere in t. Replace the latter by p A′ y … y with m−1 fresh inputs. Here y is a single fresh free variable for the whole step. In A′ replace references to parameters introduced between p and the source call by y. Keep all other binding links, avoiding capture. Both sites are read before the change and may overlap. This operation never contracts the redex. If the original term belongs, so does its transform.

- [Aligned](../formal/FrontierResearch/RedirectSpine.lean) records the retained result. Strip only the leading quantifiers of the supplier's type. Every opening there preserves agreement after ignoring m domains. Quantifiers on the way from one arrow to the next must be retained. The proof replays their openings at the same argument types with a separate bound for each cost.
- [carry](../formal/FrontierResearch/RedirectCall.lean) keeps this agreement after j extra inputs with m−1−j domains still to ignore. At the end the types coincide. The fresh variable at ∀a.a meets each request even when the domains disagree.
- [redirect](../formal/FrontierResearch/RedirectStep.lean) first weakens by one fresh slot. At the source site it can replace the variables that would escape their binders with this slot. At the destination it lifts the retained variables under each new binder. An application of the original supplier is still present with the same parameter type in the reduced proof. No proof of the reverse implication is used.

The claim is a necessary condition for membership under the displayed elimination rule. Sharpness and concrete controls are still to check.

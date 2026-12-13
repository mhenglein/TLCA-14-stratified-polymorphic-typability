# Spending the spare leaves

13 December 2026 · [issue 20](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/20) · Codex TLCA-14-bounds · base debd50346851884786ede0584b9bea3b99460490

## Plan

Let B(0) = 0 and B(n+1) = 2ⁿ. A live occurrence at level ≤ n can cross at most n−1 arrows. This gives B(n) available shallow leaves and bounds each list by B(n). For the height, keep a stronger invariant along any marked path. The path height plus unused shallow references is at most one plus (level−1)(1+B(n−1)). At a unary node the spent reference pays for the new edge. At a binary node only the opposite branch can add references. At least one reference remains for the specified mark. Derive H(n) = (n−1)(1+B(n−1)) with natural subtraction and apply the same constants to recognition and enumeration. Recheck zero, one, two and both branches. Do not infer optimality.

## Proof and outcome

The proposed bounds hold. In [Capacity](../formal/FrontierResearch/Capacity.lean) count only references that are external to the current type and have fewer than n arrows above them within that type. Write rₙ for this count. A binary step reduces the remaining budget by one. At budget one a fork has no available reference. Thus rₙ ≤ B(n) by induction. The existing spending lemma says a live binder removes at least one such reference. It follows that the leading block length plus rₙ is at most B(n), proving the list bound.

For a marked variable of positive level l let H be the height of its pruned path tree. We prove

    H + rₙ ≤ 1 + (l−1)(1+B(n−1)).

A marked leaf contributes one to the count. Crossing a unary node adds one edge and removes at least one counted reference. At a fork take a marked child attaining the larger height. The height increases by one and the level increases by at least one. The chosen child's contribution to rₙ uses budget n−1, which only decreases its count. The sibling contributes at most B(n−1) more. This proves the inequality. A hit of level ≤ n ensures rₙ ≥ 1, giving the stated bound. [pathRoom and pathHeight](../formal/FrontierResearch/Local.lean) prove these statements. The induction does not assume all occurrences use the same branch.

| n | List bound | Height bound | Shapes before filtering | Admissible single patterns | Lists per direction |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 2 | 0 | 1 |
| 1 | 1 | 0 | 2 | 1 | 2 |
| 2 | 2 | 2 | 74 | 14 | 211 |

For the small counts evaluate the lengths in [Alphabet](../formal/FrontierResearch/Alphabet.lean). The recurrence starts at 2 and replaces s by 2+s+s². At two there are 1+14+14² lists, still much larger than the nine-list [special argument](order-two.md). These uniform bounds reduce the previously infeasible order-two pattern enumeration to 74 raw shapes. The full product across nodes is still large. The [verifier](../formal/FrontierResearch/Decide.lean) uses exactly these bounds for a proposed witness.

The earlier version of C007 at [its proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2cb22ff2dad2f77ec160deb66535042070da47f9) used 2ⁿ and n(2ⁿ+1). The old existence theorem remains valid. A new witness meets the old bounds, and soundness of a permitted old witness was proved separately there. Witness validation in the current implementation is stricter.

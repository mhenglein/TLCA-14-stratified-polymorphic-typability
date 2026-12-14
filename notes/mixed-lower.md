# A returned argument preserves the comparison

14 December 2026 · [#259](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/259) · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/b3f8566434f0ef468d18709c0adb6b07fa9008c7)

Fix n and give each slot i its own first projection with arity r(i)+1≥n. Read any trimmed type B by its right length, the pairs (d,k) for which δ^d P_{k+1} has B and k+1≥n, and the positions whose domain has right length at least n. A comparison sends all pairs forwards and those at d≥n−1 backwards. It preserves the last condition wherever the source has a pair. This includes short domains that may carry several arities.

Use [rigidity](mixed-lock.md) and the earlier single-arity transfer separately for each k. A comparison is stable under skipping initial positions. Therefore by induction on the derivation of the variable under j delays, the input and the result after j positions are comparable. Apply this to the returned input of *each* projection the operator admits. The arity of that projection need not be the one carried by the argument.

Show that some pair survives at each subtree. An unused abstraction shifts positions. A call consumes one delay or, if there is none, carries a pair from its argument to the returned suffix. This supplies the length bound needed for the next call. Finally unpack the surrounding applications and the list, treating every slot as shared and allowing different histories of opening at different occurrences.

## Result

[The necessary direction](../formal/FrontierResearch/MixedLowerRead.lean#L51) holds, including empty lists. The [intermediate data](../formal/FrontierResearch/MixedLowerSeries.lean) do not require a long or short choice at unmarked positions. Opening sends a mark onwards. At sufficiently late positions the earlier one-arity result pulls it back. Already marked positions conserve their length condition in both directions.

[Returning a parameter](../formal/FrontierResearch/MixedLowerReturn.lean#L8) only requires composing these comparisons. A lambda increases the skipped count by one. A variable gives identity. At a type rule, compare before and after, drop the skipped count from both sides and compose. No equality of the two projection arities enters this proof. [Presence](../formal/FrontierResearch/MixedLowerPresent.lean#L11) uses only the comparisons, so the argument about length needs no separate reduction of a substituted term.

Single-worker Lean 4.33.1 checked the five modules and all 17 axiom lists, limited to propext, Classical.choice and Quot.sound. This establishes necessity for the intermediate comparisons. It leaves their realization and a direct computation on the original syntax to separate attempts.

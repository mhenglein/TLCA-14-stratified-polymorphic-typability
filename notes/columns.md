# Shared selectors and a local failure test

13 December 2026 · Codex TLCA-14-direct · [issue 114](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/114) · A014 · base d690333f53a10a51edcda87b509ff8fd662d8b10

## Proof outline before formalization

For r,k,m natural use S = λz₁…zᵣ.Pₖ₊₁, where Pₖ₊₁ = λx y₁…yₖ.x. Each entry of two rows of length r+1+k is I or V = λy.Pₘ₊₁. Write p U for the entire left-associated call. Test

    (λp.(p U) (p W)) S

at every n ≥ 2. Count columns from zero. Try to prove that if n ≤ k+1 and n ≤ m+1, the two selected entries must agree. The result would use all binding links directly and no extra computation on types in the criterion. A single class cannot settle the unrestricted question.

- Extract the selected domain of the type of S in a reduced proof. Even with leading arguments it should be closed and unchanged at both uses. Track a free atom of that domain all the way to the result of S. Its depth is greater than n. Earlier quantifiers therefore cannot affect the domain. Losing the context during this step would make generalization unsound.
- Replace the selected input at both calls by one new variable. Keep the two original typings of the selected entries at its domain. Substitute S for the head, reduce under the new binder and retain the simultaneous obligation of C019 with receiver D. The two different entries contradict that result.
- In reverse give S a fixed selected domain, independently opening each ignored position. Feed I or V at a type permitting self-application. Try a fully open selected domain when n exceeds k+1, and use C019 when n exceeds m+1. Test r = 0, a nonempty prefix, the last position, empty rows excluded by construction, and n = 2 on both sides.
- Either row can be evaluated alone by ordinary beta reduction. Even after arbitrary exchanges within columns, seek a proof that all proper beta descendants pass. Do not infer agreement just from the independent results. Test a failure detector using separate summaries of the two sides of the only initial redex. A vector of bits and a selector should force a distinct summary for every vector. Specify exactly what the detector sees, when it may inspect and how it rejects. Full binding data does not justify an unrestricted impossibility claim.

Use targeted Lake builds, independent review against the displayed rule, fresh replay, direct positive and negative cases and a rendered paper check. Treat all four points here as provisional until the proof and review are recorded.

## First checked answers

For k ≤ m the exact criterion is “the two calls after the root step have the same normal answer, or k+2 ≤ n”. Both calls have unique complete reductions of length r+1+k. Even for unequal answers, every first reduct passes at zero. The left and right components are evaluated before applying the first result to the second. See [the two directions](../formal/FrontierResearch/ColumnExact.lean) and [controls](../formal/FrontierResearch/ColumnControls.lean).

The lower proof reads the selected domain under the earlier binders. The first draft applied the operation for opening a type to the wrong operand by field notation. Giving all arguments in order repaired it. The upper proof with a fixed domain works for every pair with equal entries. Above k+1 even differing entries pass. The lower bound for a difference uses n ≤ k+1 and n ≤ m+1 separately. Nothing here treats a difference with m+1 < n ≤ k+1. The width construction below will choose m large enough. Initial command from formal was `lake build FrontierResearch.ColumnControls`. This is a targeted check. Independent review and integration remain separate.

## Full links and local rejection

[Issue 115](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/115) · base bf8b4c58a59da36a34ed8786d693fe14f2686286 · A014

Try a family of h selectors of a single arity. Set the row length to h+n−1 and the parameter m to that length. Each of the first h positions has at least n−1 following inputs. A fixed left side can now answer any h-bit lookup by choosing that position on the right. Check that every compound input is closed and the membership formula reduces to agreement there.

For a failure test grant each side of an application its own arbitrary predicate on the exact syntax. A pair raises an alarm if both predicates hold. Demand soundness on positives. On negatives try any strong contraction, descent to a subterm, or first choose either old entry independently at each side of each column. Even permit changes within the same width and the same two entries provided no agreeing column becomes a disagreement. Repeat as desired. The choice of intervention can read the complete input. The special family remains in the family before contraction. Afterwards even its subterms pass. The planned lower bound uses h single disagreements. In any sound alarm covering position i, crossing the right half with any other selector must give a positive. So the alarm cannot cover two of these h cases. A finite cover would miss some negative. A test allowed to compare the two beta answers jointly bypasses the assumption. This distinction must survive the final statement.

## Result of the width test

The first version used entries growing with h. This was unnecessary. The lower argument only requires n ≤ m+1 and n ≤ k+1. The updated [theorem](../formal/FrontierResearch/ColumnExact.lean#L110) takes min(n,k+1) ≤ m+1, which also admits the old k ≤ m. Now set m = n−1 and use [fixed entries](../formal/FrontierResearch/ColumnLimitRows.lean) with width h+n−1. The syntax size is at most 6+(h+n−1)(2n+7), counting each variable as one node. A draft arithmetic proof left a reflexive inequality after rewriting. Explicit reflexivity closes that case.

[At least h pairs](../formal/FrontierResearch/ColumnLimit.lean#L73) are needed for h ≥ 2. [Exactly h suffice](../formal/FrontierResearch/ColumnLimitExact.lean#L30) on this family. The theorem quantifies over arbitrary predicates on each side. The downstream predicate may use joint information but must be sound for the term it receives. It has no record of the original redex. A history of the two calls saved before contraction is outside this model. [One message](../formal/FrontierResearch/ColumnLimitExact.lean#L38) from the left before seeing the selector must have a distinct value for every bit string. This latter bound concerns the original term without a prior exchange.

Commands in formal were `lake build FrontierResearch.ColumnLimitSize`, then the integrated Lake build and the complete axiom readback. No assertion of novelty. The scope of the [source comparison](../sources/README.md) is unchanged. Targeted searches for Giannini, Ronchi Della Rocca, stratified polymorphic typability, TLCA 14 and Lean again found the TLCA listing and OpenTCS. This was a discovery check, not evidence of absence.

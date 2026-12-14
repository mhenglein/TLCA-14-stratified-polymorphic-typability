# Counting pending arguments across uses

14 December 2026 · [#225](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/225) · [Mathematical critic #226](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/226) · Codex TLCA-14-span · base [52ebce5](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/52ebce5e854f4fbc2e9cec22aa84f7ce616d9213)

## Question and proposed route

Can one read nested calls with arbitrary delays directly from binding positions? Take a finite block of m slots each supplied with P, the first projection of arity s=k+1. Inside the block build trees from the slots, application and unused lambdas. Allow many such trees at one fresh observer z which receives them as arguments. All slots have indices below m. Slot zero is supplied last. A delay is a new lambda whose parameter is unused. The main order is n≥2.

1. Give a leaf its own binding and zero pending arguments. A delay adds one. At F A with a positive count on F, skip the input and subtract one. With zero on F, take the binding returned by A, adding k to the count for A. Evaluate all subtrees, even skipped arguments. Substituting P throughout actually gives a beta path to that many delays around P.
2. Give slot i one unknown length Lᵢ≥s. A subtree returning i after d delays has length Lᵢ+d. At a call where F has zero pending arguments require length(F) = s + length(A). These are signed differences of two lengths. To prove necessity when n≤s, follow the rightmost path through arrows, ignoring quantifiers. A legal opening cannot reach the end below n arrows. Use a beta reduction of the substituted F to P to count its domain and return, preserving both lengths by [pruning](../formal/FrontierResearch/GrowLength.lean#L6). Use [the same row](../formal/FrontierResearch/DifferenceBlock.lean#L46) for all occurrences.
3. First try the converse on arbitrary nested first inputs xᵢ A and delays. Given the lengths, write U₀=∀a.a, Uᵣ=U_{max(0,r−s)}→U_{r−1} for r>0. At every r≥s the type has s arrows returning its own first domain. Every equation allows a direct call and every delay ignores the indicated input. For n>s instead use [independent openings](../formal/FrontierResearch/Trees.lean#L62) and universal skipped inputs.
4. Test the full binary extension separately. A skip is sound for the numerical test, but the proposed fixed types at a skipped position might already require a particular input. Look for two different uses returning at the same depth. Separate any sufficient condition from the full converse. Check order two, a positive cycle, disagreement only after nesting, empty data and a repeated argument at a position which can be skipped.

The proposed test uses no type search. All implications above require proof. The input restriction matters for [Q002](../research/questions/Q002.md).

## First checked result

For an arbitrary tree [evaluate](../formal/FrontierResearch/SpanTree.lean) gives a path to the predicted delayed projection. [Read the right lengths](../formal/FrontierResearch/SpanMeasure.lean) with all skipped calls included. [The observed condition](../formal/FrontierResearch/SpanWalk.lean) holds inside arbitrary programs. Along any finite beta path to a block, mark every occurrence of one of these trees in any further reduct of the body. For a first call giving slot i the value of j delayed by d, put weight s+d from i to j. Permit walks in either direction, negating weights backwards. If n≤s, every closed walk must weigh zero. A single walk may use several different reducts.

There is a [converse](../formal/FrontierResearch/SpanExact.lean) on a block whose fresh final parameter collects any finite list of the trees. It covers all nested first calls and arbitrary unused lambdas. At n≥2, membership is equivalent to n>s or zero weight on every closed walk. Only the original list is needed. [Lengths](../formal/FrontierResearch/SpanRank.lean) are obtained from paths to one origin in each component. Spread different components far enough apart. There is no guessed labelling in the walk criterion.

For general applications the same converse holds with the following additional hypothesis. When a call skips an argument, let (j,d) be the binding and the positive number of pending arguments on the function. Let (p,e) describe the argument. If a walk from i to j has weight d, require a walk from i to p of weight e+s. This is [Covered](../formal/FrontierResearch/SpanExact.lean). In the [sequence of types](../formal/FrontierResearch/SpanLine.lean) the displayed arrow prescription above is needed only at lengths actually occupied by a slot. At every other length give the next ignored parameter a fresh universal domain, available at cost two. A skipped call can therefore take an arbitrary input unless its length coincides with a slot. The additional hypothesis then supplies the exact equation.

Targeted Lean 4.33.1 passed on ten modules with 48 named theorem reports. The [later counterexample](skip.md) refutes the unguarded converse. The aggregate inventory, adversarial controls, independent readings and clean replay belong to the combined release.

## Integration

The [combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/9cd0f901d16357f31b9a0baaa52f21554913e4c2) uses one induction for both copying and selective supply. See the [article](../paper/span.tex), [review](../reviews/span.md) and [replay](../results/span-formal.txt).

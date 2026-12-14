# Following forced positions in every projection list

**Outcome.** [C112](../research/claims/C112.md) proves the direct test for all these lists. [Article](../output/pdf/positions.pdf) · [Review](../reviews/positions.md) · [Clean verification](../results/positions-check.json). The dated note below records the original stage of work.

14 December 2026 · [#246](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/246) · [independent attack #247](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/247) · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/0e7431cb8e541566d56ef95c40b147e627fd6a92) · Candidate proof pending verification

## Question and scope

Take the finite lists of [A033](../research/approaches/A033.md). A tree is a slot, an application, or δt, where δ introduces a lambda with an unused variable. The collector and suppliers are exactly as in [the article](../paper/calls.tex). All slots receive the first projection P of the same arity s≥1. For order n>s and n≥2 every such list passes. Fix 2≤n≤s below. We ask for one direct operation with both implications for **every** list, even when the pair in [C106](../research/claims/C106.md) is missing. This still leaves arbitrary suppliers, bodies with used binders and [Q002](../research/questions/Q002.md) open.

## Test

Use each slot and each occurrence of a subtree as a separate vertex. Distinguish two occurrences even if their trees are equal. A position (v,i) means i arguments past v. Start at position zero of each slot, including unused slots. Call positions reached by the following rules **required**.

A comparison (a,i) → (b,j) has three effects.

1. Draw the length equation h(a)−i=h(b)−j. This is an integer difference, with no truncation.
2. From a required (a,i+d), also require (b,j+d) for every d≥0.
3. From a required (b,j+d), also require (a,i+d) when d≥n−1.

Use only the following comparisons. A plain vertex here means position zero.

- Compare each slot to each occurrence bound by it.
- At an unused abstraction, compare the body to position one of the abstraction.
- At each application f A compare position one of f to the application.
- Whenever position zero of f is required, compare A to position s of f.

Retain the old positions and comparisons. Reject if the equations give a closed walk of nonzero signed weight. Accept at closure otherwise. The rules start with actual binding links. There are no choices of position labels or type assignments in this test.

**Why it stops.** With N vertices any consistent set of equations implies a difference of at most (N−1)s along a connected pair. Take a simple path, since every cycle has zero signed sum. A required position is connected by comparisons to a slot at zero. Its index is exactly the difference to that slot. Thus no index above (N−1)s can appear before inconsistency, even with arbitrary interleaving. One may check the equations before each propagation round. At most one further comparison per application can be enabled. The empty graph accepts.

## Why the requirements should be necessary

Use a common trimmed context for slots and the reduced derivations of all entries as in [C092](../research/claims/C092.md). At a vertex take the resulting type C, with h equal to its codomain length. Each length is at least s. For a vertex under a delay we can keep its larger context. For the proof alone, interpret a required position i by the existence of a typing of δ^i P at C in the empty context. This uses a closed term. Its length must be at least i+s.

Here are the individual steps to verify.

1. A generalization or opening carries δ^i P forward at the same type as the term. For a reverse step from i≥n−1, a lookup at the old type T reaches the new type by the opening. For a generalization the name may occur in T, so one cannot generalize that lookup. Instead open the new type back at the original atom. For the opening case use [C098](../research/claims/C098.md) on the lookup and the delayed projection at the common new type. The common length is at least i+s. The projection is closed, so the lookup assumption can be removed. Lengths stay fixed because the terminal atom of a path of length ≥n is inaccessible to a leading opening. Thus any intervening steps give a comparison in the indicated direction.
2. At an arrow X→E, δ^(d+1) P has the arrow exactly when δ^d P has E. Use inversion at the trimmed arrow and discard the unused parameter in one direction. Weaken and abstract in the other. This gives the unconditional comparisons for applications and delays, composing with step 1.
3. The extra comparison is enabled when P itself has the operator type X→E. The input type X has length ≥s. The length of the arrow is the length of X plus s by [the projection calculation](../formal/FrontierResearch/SpanDepth.lean#L23). Invert the first lambda. Replacing its parameter by δ^d P at X and abstracting an unused variable gives δ^(s+d) P at X→E.
4. Conversely suppose both P and δ^(s+d) P have that arrow, d≥n−1. Invert their first s lambdas together, opening intervening quantifiers with the same fresh names. The final common type is shared by the first parameter of type X and δ^d P. The length at X is at least d+s. Apply C098 and remove the unused context. This gives δ^d P at X.

The original slots can all start at zero by the common projection typing. The proof would therefore interpret every propagated position and equation with the same choices throughout. A nonzero cycle would contradict these equations.

## Why the requirements should suffice

Choose integer heights solving the final equations, shifted so that every vertex has height ≥s. Mark exactly the required positions in a word of each such length. Every mark has at least s positions left, counting itself, since it came from a slot. On equal-length words write U≼V if every mark of U occurs in V and the words agree from index n−1 onward. The comparisons give this relation on the specified suffixes.

Write p=n−2. For a word W build a type F(W) with one arrow per position, ending in a fixed atom. At a marked position i its input type is F of the suffix of W beginning at i+s. This is a shorter word. At an unmarked position i use a distinct variable bound immediately before arrow max(0,i−p). Order binders at the same position by increasing i. Each variable has level at most p+2=n in its body. The placement of the binders is important. Putting all of them first would miss late independent inputs. Binding each only at its own arrow would prevent changing the early positions of a slot before using it as a value.

An equivalent representation simplifies handling of names. Allow an unused binder even at a marked position and pad the prefix with unused binders for short words. Write R of the empty word for the final atom. In R of a nonempty word use the prescribed closed input at a mark or de Bruijn index p at an unmarked first position. Its codomain is ∀.R of the tail. Then F(W)=∀^(p+1).R(W). The extra unused binders have cost zero under the displayed rule.

- **Change of use.** If U≼V, a term at F(U) also has F(V). Open the leading p+1 binders for positions 0 through p. At a change from unmarked to marked insert the required input of V. Use fresh atoms elsewhere. The demanded domains already present on both sides agree since their suffixes start at least s>p positions later. Thus the result is the corresponding opening of F(V). Generalize back at the fresh atoms in reverse order, also introducing the unused quantifiers. The reverse closing is carried out for the target opening, which uses only fresh atoms.
- **Application.** Open the first p+1 binders of the operator. If its first bit is unmarked, use the actual input type at the first opening. If marked, the extra comparison and change of use supply precisely the needed input. Open the other p at fresh atoms. After application generalize back these p names. The next binder was already waiting at the start of the codomain. This gives exactly F of the tail. Apply change of use at the result.
- **Abstraction.** For the inverse operation, give the body the type F of the desired tail, using its comparison. Open the first p binders at fresh atoms, leaving the next one intact. Introduce the unused parameter with the prescribed domain or a fresh atom. Regeneralize at the root. The same operation works with a used parameter at a marked first position if the body proof uses precisely that prescribed assumption.
- **Slot.** At position zero of each slot there is a mark. Its domain is F of the suffix at s. Start with the first parameter at that type, introduce the next s−1 unused parameters as above from right to left, then abstract the used first parameter. This derives P at the slot type. Change of use handles all occurrences separately.

Together these steps would give types to all entries under one list of assumptions. The [collector lemma](../formal/FrontierResearch/SpanTable.lean) finishes the construction.

## Falsification and remaining work

A direct scratch implementation repeatedly propagated positions and checked the signed equations. It agreed on 2,107 checks with the already known answers for n=2,…,8 and s=1,…,8. The tests covered d=0,…,s−1 in C105, q=1,…,8 in C107 and the passing C108 case, the other C108 case and all five C102 choices at s≥2, the skipped (x y) (δ x) at s≥2, empty lists, single slots and x x. These checks only test examples. They cannot establish either direction.

Check in Lean the two operations on the leading binders, the common inversion through intervening quantifiers, and the passage from inductively required positions to a bounded graph. Independent review and a fresh combined run are needed before promoting any claim.

# Reconstructing the path test

13 December 2026 · [paper milestone](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/b5a228a) · [proof milestone](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/29b7dbe)

A fresh AI reader was asked to start with the question and manuscript before looking at Lean. The reader compared the level formula with hit depth, checked the redex contradiction, and checked the roles of Syntax, Mask, Wire, Closure and Low. This was separate from the [definition review](source.md). These are AI-assisted checks, not external peer review.

## Reservations and response

The reader regarded this as a graph-shaped derivation certificate. Draw retains the syntax of the term, and Wire retains the positions and directions of quantifier steps. The marking is neither canonical nor bounded by the input here. We agree. Page 1 makes the retained information explicit.

What changes is what must be supplied and checked. For a fixed marking the graph has no guessed type at an assumption, subterm boundary or replacement. It has no typing predicate. Only paths leading to hits may introduce structure within an edit. Testing the least partition for clashes, cycles and forbidden paths suffices. The reconstruction bounds the entire shared representation by the number of occurring port classes. This is the structural content we claim. It leaves open a more restrictive request for a canonical or purely reduction-based description.

The reader also cautioned that arbitrary fillings of a split graph need not descend. Only pullback is used. Page 3 now says so explicitly. The finite size bound there follows because no directed path can revisit a port and branching is at most binary. Like the fresh naming convention, that bound is on paper. The displayed rule and the unverified journal comparison are distinguished on pages 1 and 4.

## Verification

The proof and checker match the source hashes in the [receipt](../results/paths-check.json). All 35 declarations in the inventory were located in their listed source modules. The four pages were rendered and visually inspected. The 16 declaration links target the indicated declarations at the pinned proof revision. The final manuscript changes after the first pass concern scope, the direction of pullback, and the elementary size bound. No proof source changed.

## Dissent from a second, paper-only reader

A separate reader used the original question and manuscript without Lean. They reconstructed the fork conditions, box and reference interpretation, context freshness, common replacement and two directions via graph unfolding. They agreed on the redex counterexample and the positive derivation for D I. They disputed that the edit grammar alone gives a characterization independent of derivation structure. They also asked for an explicit grammar, a shared-port argument across depths, a check against hidden hits and an exact order-one class.

A reference is a relative index, not an absolute binder. Shared subtrees need not occur at a common depth. Each incoming scope test must pass separately. A skip in a pop at depth d excludes any index referring to the removed box or beyond, even after graph identifications, because tests run on the merged graph. A hit demands a leaf, so no merger can place a fork above it on that fixed edit path. Colour tests exclude hidden occurrences in a push. Shared port values represent raw syntax. Only the path from its use site determines the meaning of a reference. The low-order equivalence is stated in the first paragraph of page 4. We keep the normal-form discrepancy literal and infer no intended replacement wording.

The operational objection motivated a second approach using tables precomputed independently of the input. It is separate from the correctness of the marked-path equivalence.

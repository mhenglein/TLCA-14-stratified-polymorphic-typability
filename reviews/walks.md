# Review of the finite colouring criterion

13 December 2026 · [issue 11](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/11) · [proof snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2cb22ff2dad2f77ec160deb66535042070da47f9) · [paper](../output/pdf/walks.pdf)

These are independent read-only Codex reviews. They do not constitute external peer review or establish priority.

## The substantive objection

An adversarial reader rejected the first proposed argument at d9cdc01 as incomplete. A bound on the number of quantifier steps is compatible with arbitrary data in each replacement. A graph could still hide a partition, a choice of names or an external assignment. The reader required a finite alphabet, deterministic connections and a simultaneous filling of the untouched parts.

After f2f6d10 and 2921131 the reader accepted the fixed bound on local witnesses. The main reservation remained. A list of paths still gives information about where the normalized derivation changes sharing. Thus this is a structural colouring theorem, with a genuine restriction on local data, and no claim of a canonical invariant obtained solely from beta reduction. In particular we do not treat the earlier unbounded [table result](../research/claims/C005.md) as a solution.

## Source and formal scope

A separate reader checked [the display](https://tlca.di.unito.it/opltlca/opltlcasu21.html), [Syntax](../formal/FrontierResearch/Syntax.lean), pruning, detour elimination, capacity, the two translations and open terms. The reader flagged the infinite ambient type, the quotient over it and the length cutoff in 2921131. In response [Direct](../formal/FrontierResearch/Direct.lean) proves the actual cycle and test conditions and [Support](../formal/FrontierResearch/Support.lean) restricts them to sites printed in the finite link list.

On rereading 2cb22ff the reviewer accepted the substantive bounded-colouring result. Three qualifications matter. The term generates auxiliary sites deterministically. It does not take a graph as input. The walk conditions use least closure and balanced matching, with no regular-language claim. Finally, Lean gives a finite list of sites and logical walk predicates. It does not certify the complexity or a program for saturation. The paper states these limits, gives the path grammar and handles unused free-variable slots. No journal full-text comparison was available.

## Paper before Lean

The first mathematical reader tried to reconstruct the argument from the problem and a five-page draft. The reader found the proofs of saturation, scope, erasure, cancellation and the prefix bound too compressed. They also asked whether the level of the identity type made self-application impossible at one. A second pass over the named Lean lemmas resolved those mathematical objections. Using ∀a.a for x lets the function occurrence take any arrow at one. The identity supplied to D forces a fork and prevents this at one. The printed converse about normal forms is false by the ordinary redex I I.

The revision adds the matching grammar, simultaneous scope argument, four detailed lemmas and the low-order derivations. It distinguishes a simultaneous hit from two successive entries. The reader preferred a formal proof of the smaller palette or removing it. We retain the elementary specialization as an explicit paper corollary, with a proof in both directions. The audited theorem uses the larger alphabet and is independent of this sharpening. We similarly give the polynomial verification argument on paper only.

## Independent rereading of the expanded argument

A further reader used only the TLCA display and the seven-page draft, without opening Lean or the program. The reader found the shared identity example coherent and no counterexample to the nine lists or to the general test. They still requested more detail on erasure, normalization and the bounds B and H, and questioned whether the order-one statement could refer to normalizable terms. This was a qualified reading, not an endorsement of completeness.

Pages 4 and 7 now explicitly count the unary gaps, give the two introduction cases under erasure, and spell out the induction compressing chains of openings. These are the [path height](../formal/FrontierResearch/Local.lean#L110), [pruned introduction](../formal/FrontierResearch/Normalize.lean#L80) and [compression](../formal/FrontierResearch/Blocks.lean#L44) lemmas checked separately in Lean. Page 6 rules out the proposed reading using the two-step reduction D I → I I → I and [belowTwo](../formal/FrontierResearch/Low.lean#L141). The last adjustments are the integrator's response. We cannot verify the authors' historical intent.

## Software and proof checks

The [order-two checker](../experiments/order_two.py) uses direct ties and equality closure on integer sites. The proof uses private common parents, matched walks and well-founded reconstruction. The integrator checked the root, lambda and function restrictions against the normalized blocks and the monotonicity needed for pruning. [E001](../experiments/records/E001.md) exercises both sides of the projection threshold. Its [output](../results/order-two.txt) agrees byte for byte with the clean run. No finite batch of examples establishes the theorem.

The [clean source receipt](../results/walks-check.json) and [formal log](../results/walks-formal.txt) record 43 passing tests, the four control outputs and a fresh Lean 4.33.1 build with 194 exact axiom audits and kernel replay. The integrator checked all 33 declaration links in the rendered paper against the audited revision. The [source log](../sources/README.md) separates prior inference and unification methods from this claim.

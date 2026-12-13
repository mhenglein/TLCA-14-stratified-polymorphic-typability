# Reading the projection proof

13 December 2026 · [issue 9](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/9) · [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/70e434cde31ab680e5a347e4d280fe9d89a83120)

These are independent Codex readings, not external peer review.

## Independent lower-bound attempt

A reader given Q001 independently identified the persistence of free occurrences into the returned input. One step in that attempt equated the type of the argument occurrence of x with the type assigned to the projection at the outer application. That equality is unjustified. An arbitrary type assigned to the projection need not even equal the type assumed at the inner lambda rule. The checked proof uses width only within the body. SelfCall.demands propagates failure of locking separately through changes above the abstraction.

## Mathematical reading before Lean

A fresh reader worked from the TLCA display and the paper alone, checked the thresholds at arities one and two, reconstructed the counter for arbitrary trees and raised six clarity issues. The revised paper defines the external free names of the first domain explicitly. It distinguishes the two uses in the width inequality and states the substitution fact for an unlocked domain. It now quantifies over arbitrary projection derivations, limits persistence to free occurrences in the assumption and explains the final matching at the application. No mathematical counterexample was reported. These edits clarify the proof without changing the theorem.

## Separate source and Lean reading

A second reader compared Syntax, Rigidity, Uses, Return and Trees against the displayed problem at 70e434c. The arity offset, unrestricted lower bound for a syntactically present self-call and all tree associations in the upper bound checked out. No semantic objection to C006. The reader flagged the need for a normalization proof on the separate fixed-alphabet route. Neither reader supplied missing journal evidence.

## Verification

The integrator checked all 12 declaration links in the rendered PDF against 70e434c and inspected each page. The three-page build produced no TeX warnings. The [clean checkout receipt](../results/projection-check.json) records the source hashes and commands. All 35 infrastructure tests and the [63-declaration kernel replay](../results/projection-formal.txt) passed. The experiment manifest is empty.

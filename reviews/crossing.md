# Review of sharing both sides of an application

15 December 2026 · [#272](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/272) · [A039](../research/approaches/A039.md) · [Proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/00c54ad9b72167fd8082034072d9eaf104b8bab3) · [LaTeX](../paper/crossing.tex) · [PDF](../output/pdf/crossing.pdf)

## Adversarial check

A read-only reviewer challenged the two-edge example before publication. The reviewer agreed with generalizing after the inner application and suggested an alternative argument using a fixed domain for the intermediate abstraction. That alternative would need an additional lemma. We make no claim for it. The checked proof uses [arbitrarily many initial abstractions at one type](../formal/FrontierResearch/CrossingDelay.lean#L43).

## Independent source review

A separate read-only reviewer checked the [displayed TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu21.html), [problem](../research/problem.md), type levels, elimination rule, nine new proof modules and audit entries at the proof revision. The reader found both directions of each scope and application equation, explicit erasure checks, arbitrary open inputs in a common environment and no proof gap by inspection. Endpoint equality forgets multiplicities. The family is finite and nonempty. The reviewer confirmed that mixed pair thresholds have no rule and the graph theorem takes a finite path, preparation, tree, expansion, compilation and projection bounds as hypotheses.

The reviewer's concluding reference to the original question remaining open concerns the general graph route. [C034](../research/claims/C034.md) already supplies an all-term machine criterion. [Q002](../research/questions/Q002.md) asks for a further result without that machine. The review is for the displayed system. The journal comparison remains unverified.

## Independent paper reading

A fresh reader first checked the problem, the TLCA display and the draft article without opening Lean or earlier reviews. The reader questioned whether the long-case proof silently transported one edge's type openings to all the others. We checked the [actual construction](../formal/FrontierResearch/CrossingPair.lean#L37). Only the chosen edge is rebuilt. Its two first inputs receive the whole corresponding meets and the existing rules above those calls stay in place. The common arrow and argument premises are available in the reverse direction from the application rule itself.

We separated these two steps in Section 3, made the original scope and fresh binders explicit, clarified the missing-use check and fixed trimmed type in Section 4 and displayed both full abstractions in the worked example. The reader checked the revised proof and withdrew the principal objection. The reader also wanted the exact supplied redex in the depth-two proof emphasized. We revised the sentence to state explicitly that the lock there is on f in (λf.Cₛ[f]) Pₛ₊₁ after exposing that application, while the first projection is still supplied. The earlier use of the scope theorem concerns a different binder p.

A second paper-only reading independently checked the two thresholds, rewiring, the missing input and the scope limit. That reader requested a definition of the arrow count and an explicit proof that substitution preserves the exact type. Section 4 now gives its recursion, the substitution inequality, the three judgements at the same A and the contradiction after r(A)+1 steps. Section 2 identifies the imported facts and explains substitution. The integrator compared these edits to [plug](../formal/FrontierResearch/Contract.lean#L35), [run](../formal/FrontierResearch/OverlayProfile.lean#L26), [rightLen](../formal/FrontierResearch/Spine.lean#L8), [arityLE](../formal/FrontierResearch/TailEta.lean#L7) and the [iteration](../formal/FrontierResearch/CrossingDelay.lean#L29). The proof files and theorem statements are unchanged. The second reader did not review the final wording.

## Verification

The integrator ran the [clean check](../results/crossing-check.json) on the committed proof with one Lean thread. All 81 project tests and four E001 controls passed. E002 timing was unscheduled. Lean 4.33.1 checked [3,341 exact axiom sets](../formal/audit.json) including 54 new theorems, with [fresh replay](../results/crossing-formal.txt) across 547 modules. All 1,124 source hashes were checked against the pinned Git objects. The [dependency check](../notes/crossing-dependencies.md) excluded the contact and colouring modules for these 54 results. No full characterization or impossibility follows from these checks.

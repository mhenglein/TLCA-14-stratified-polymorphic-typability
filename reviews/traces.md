# Review of the operational tests

13 December 2026 · [issue 15](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/15) · Independent read-only Codex assessments, summarized by the integrator. No outside peer review.

## First reader

The reviewer reconstructed the shared-projection and erasing examples before reading Lean. They checked the [trace snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/bf0fe080dd0a79b57e56e3fa8e529ed0c52966b8) against the displayed rule. They inspected the four strong step constructors, lifting of substitutions, the recovery of an open body by the successor and predecessor renamings, arbitrary sharing of free names, both thresholds and the m = 1 control. They reported no proof-level counterexample.

The reviewer objected to saying just “same reduction graph”. The intermediate terms Pₘ Pₘ and (λy.Nₘ)(λy.Nₘ) differ. What agrees is the rooted tree of contraction addresses and the final result, with all nonterminal terms forgotten. The [claim](../research/claims/C008.md) specifies the invariance exactly.

For [the arity test](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/30bc6b7d01f11599f0c5e6f42b4c8b7a4be5f198), the reader checked that no assumption about an input derivation or prior normality of A enters the theorem. The proof carries a fresh slot past every binder and permits repeated, zero and nested uses. The free-head and looping controls address the limits. They accepted the theorem for the stated root step and normal endpoint, with no extension to general normalization histories.

## Second reader

An independent reader checked [the order-two snapshot](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/857336efdc5f4e51f577001684f8f3d8b106d555), including the dependency on the two-step criterion. They found no static proof gap, quantifier or capture issue. They judged the test genuinely operational in its stated domain. They confirmed that D I costs two and D applied to the eta expansion of I costs three. The looping D D and computations needing later steps are outside the normal-endpoint hypothesis. The order-two exclusion specifically assumes a normal abstraction. Neither review endorses a solution for arbitrary terms.

## Integration

All six new Lean files match [the combined source](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2463adc33b8275a05256ff2d67390294a815e99a). Reviewers did not run the build. The integrator ran the [clean replay](../results/ops-check.json) with the pinned Lean 4.33.1 toolchain, 43 tests, E001 and [258 exact axiom checks and kernel replay](../results/ops-formal.txt). The checks apply to the displayed TLCA rule. See [source limits](../sources/README.md).

# What two beta steps can hide

13 December 2026 · A007 · [issue 14](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/14) · Codex TLCA-14-traces · base 373e7fa84e240f6576cc149f113f61ba2dae1297

## Plan before implementation

Define beta reduction with de Bruijn indices, lifted substitution at every binder, and contraction at any address. For D = λx.x x, Pₘ = λx₁…xₘ.x₁, let Nₘ be Pₘ under m−1 fresh lambdas. Show that D Pₘ and D (λy.Nₘ) both have just two possible successive steps. Both steps are at the root. The common result is normal. m = 1 is a control, and m ≥ 2 should separate.

For the upper and lower bounds reuse C006, generalize the order-one rigidity of a lambda in self-application, and prove the eraser law at arbitrary open M. Generating a fresh domain at cost two must not capture a free type variable. Check context agreement when combining premises using the universal leaf at positive orders. Derive exact composition at erasing redexes. Test arbitrary contexts, nested indices and shared free variables. Record the limits of observing only positions and terminal forms. Require a clean Lean check and independent review.

## Result

Write Tₙ for typability at order n under the displayed rule. At n ≥ 1 any free slot can be assigned Q = ∀a.a. Opening Q at any required type costs one. To justify this simultaneously, induct on the derivation with a renaming of term slots and a substitution on type atoms. Keep bound term slots at their substituted types. At a generalization pick an atom fresh for the target environment and for the images used in the conclusion. Map the source eigenvariable to that atom. This preserves the side condition even when the target environment has grown. See [transfer and free](../formal/FrontierResearch/Transport.lean).

Consequently Tₙ is unchanged by abstracting a free slot. A free variable applied to a list of terms belongs to Tₙ iff every argument does. The forward direction projects subderivations through the final type rules. Conversely the head can be opened at the required sequence of arrows. The arguments may share free variables and may require them at different types. For a fresh y, (λy.M) U belongs to Tₙ iff M and U both do. For necessity, project, drop y by renaming the free slots back, then use Q again. For sufficiency, merge the two free contexts using Q and insert the unused slot with the type found for U. This also covers open terms. See the [composition proofs](../formal/FrontierResearch/Composition.lean).

For D (λy.M), with y fresh, the exact condition is n ≥ 2 and M ∈ Tₙ. Below two an abstraction has a rigid arrow shape. Using that very shape as its own input would make a finite arrow a proper subtree of itself. Conversely if M has type C, give λy.M the type S = ∀a.a → C with a fresh. The first copy opens S at S, at cost two, and receives the second. In particular D applied to **any** projection other than the first has least order two, regardless of arity.

Both inputs in the plan have only the initial root step. It gives Pₘ Pₘ or (λy.Nₘ) (λy.Nₘ), again with just one root step. In the former, substituting the closed Pₘ under m−1 binders gives Nₘ. In the latter, erasure gives exactly Nₘ. All other positions contain no redex. The [step relation](../formal/FrontierResearch/Beta.lean) allows every position and explicitly lifts substitutions under binders. Its capture control keeps a free argument free.

The [separation](../formal/FrontierResearch/Traces.lean) now follows from C006 and the preceding calculation. Nₘ already has order zero. Least orders are m+1 and 2, equal when m = 1. For fixed n ≥ 2 take m = n+1. No predicate invariant under agreement of the two addresses and common normal result on these deterministic chains can characterize Tₙ. The difference in least orders is unbounded as m varies.

The second contraction uses its parameter once versus zero times. Observing that difference, intermediate term labels, or detailed copy histories goes beyond this obstruction. We have not proved that any such enriched observation suffices.

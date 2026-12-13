# What if every new binder is used?

13 December 2026 · A015 · [Issue 120](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/120) · Codex TLCA-14-etaorders · base 69eebae87b9547a822ce6e46aaca7693b46202d2

## Route before implementation

Try Eⱼ = λx.λz₁…zⱼ.x z₁ … zⱼ in the second entry λy.Eⱼ. It sits just outside the binder surplus obstruction. Test the prediction that D can share I and this entry exactly from order j+3.

1. For any second entry λy.t let r count the leading lambdas in t. At order r+1 the common first domain of the identity has at least r result arrows or has a bound final name. The codomain has at least as many result arrows as the domain. The existing Frame lemma should prevent self-application at r+1. Check the off-by-one on the outer λ and that t can refer to y.
2. Build the endofunction tower H₀(a) = a and Hᵢ₊₁(a) = Hᵢ(a) → Hᵢ(a). The term Eⱼ returns its input after expanding it on j fresh arguments and should have type Hⱼ₊₁(a). Use ∀a.Hⱼ₊₂(a) for both entries and try a → a on the function side of D and a on the argument side. Check the actual cost in the quantified body.
3. Use the two cases of the selector theorem to turn this into a statement entirely about closed programs. Test orders just below and at the thresholds for j = 0,1 and a shorter selector. The proposed converse concerns precisely Eⱼ, not every use of j arguments.

## Result

The predicted threshold holds. The stronger necessary condition [arityBound](../formal/FrontierResearch/TailEta.lean) applies to any λy.t including open terms and bodies that read y. For Eⱼ, [etaCriterion and etaSwitch](../formal/FrontierResearch/TailEta.lean) give matching upper bounds. When the first selected input is I and the second is λy.Eⱼ, the closed selector program with k trailing arguments succeeds precisely at n ≥ min(k+2,j+3), for n ≥ 2. The two tests have distinct roles. A short enough selector lets the inputs separate. With the longer selector the two entries must work together.

For k = 3 the least permitted orders are 3 and 4 for j = 0 and 1 respectively. With k = 1 and j = 2 the order drops to 3. See `etaControls`. When j = 0, this recovers the exceptional input from #119. The count of enclosing binders alone cannot be sufficient. The equally long projection λx.λz.x fails at every order in the joint test by the surplus obstruction.

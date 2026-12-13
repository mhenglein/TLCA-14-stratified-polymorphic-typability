# Testing in every surrounding term

13 December 2026 · [issue 34](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/34) · Codex TLCA-14-contexts · base b867ddb4171237c648256dc5ba1ea1c8ce3805a6

## Plan

Start with a pair of closed terms that pass the strong observation of issue 32 despite different least orders. One caveat is that a new context might feed an argument to the outer lambda before its body erases the difference. Protect each term as the argument of (λw.I), which preserves the order test at positive orders. Test these new terms inside arbitrary open lambda terms with any number of holes. Prove the closure by induction on contexts extended with pairs of protected residuals. Verify substitution and renaming under binders, copying, erased diverging contexts, and exact normal results. A negative result applies only to predicates invariant under this explicitly stated observation.

## Result

Let E(A) = (λw.I) A for fresh w. If closed terms A and B pass [the observation](silent.md), E(A) and E(B) pass it in every surrounding term. This includes open terms, any finite number of occurrences of the hole, and computations that may diverge.

Fix a witnessing relation. [Surround](../formal/FrontierResearch/Contextual.lean) contains identical variables and pairs E(a), E(b) for related closed a, b. Close it under application and abstraction. The constructor trees agree. Free variable positions agree since the guarded pairs are closed. Renaming preserves the relation. For simultaneous substitution take related images at each variable. Under a lambda the nearest image is the variable itself. Shift every other image. At a guarded pair the substitution fixes both closed terms. Thus substituting related images returns related terms, even if substitution copies a guarded pair.

Check every beta step in either direction. Inside a guard the witnessing relation matches internal steps and [closedness is preserved](../formal/FrontierResearch/Ground.lean). Erasing gives I. Under a lambda or in either child of an application use induction. At a new root redex the parameter addresses agree, and the substitution result gives related successors. No globally normal term contains such a guard because the guard itself is a redex. Thus normal states agree exactly. This proves [the context lemma](../formal/FrontierResearch/Contextual.lean#L151). A term with free slot zero playing the role of the hole represents a context. All its other free slots are ordinary variables.

Take the pair Tₘ(D,U,Lₘ) from [the exchange proof](exchange.md), for first and last projections U of the same arity. The second argument of f is identical. Thus the [three-stage lemma](silent.md) applies, and the guard gives equivalence under every test above. By the erasing law, the exact thresholds stay m+1 and two. The [separation](../formal/FrontierResearch/Hidden.lean#L75) uses k = m−1. Setting m = n or any larger arity gives the [fixed-order impossibility](../formal/FrontierResearch/Hidden.lean#L83) for each n ≥ 2. At m = 1 there is no gap.

A fresh observer that separately tests the two projections can distinguish them for m ≥ 2. Lean checks this negative control in isolated. The impossibility theorem leaves such tests and additional operations like exchange outside its scope. It does not classify all terms.

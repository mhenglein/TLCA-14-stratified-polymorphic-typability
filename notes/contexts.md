# Testing in every surrounding term

13 December 2026 · [issue 34](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/34) · Codex TLCA-14-contexts · base b867ddb4171237c648256dc5ba1ea1c8ce3805a6

## Plan

Start with a pair of closed terms that pass the strong observation of issue 32 despite different least orders. One caveat is that a new context might feed an argument to the outer lambda before its body erases the difference. Protect each term as the argument of (λw.I), which preserves the order test at positive orders. Test these new terms inside arbitrary open lambda terms with any number of holes. Prove the closure by induction on contexts extended with pairs of protected residuals. Verify substitution and renaming under binders, copying, erased diverging contexts, and exact normal results. A negative result applies only to predicates invariant under this explicitly stated observation.

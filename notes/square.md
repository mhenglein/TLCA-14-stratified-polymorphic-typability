# One normal abstraction twice

13 December 2026 · [Attempt](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/147) · base 88da5b7665f571cb7d112dc69a639bc2869a8c24

Question from [Q002](../research/questions/Q002.md). Does direct self-application of a normal form already require the whole order test? Distinguish V V, with independent copies, and D V, with one shared copy of V. [C009](../research/claims/C009.md) decides the second at order two. Aim for a uniform reduction in the other cases.

Use the closed normal argument B from [C047](../research/claims/C047.md), with its free variables closed first. Test A = λa b. b I and V = λp u. u (λz. p z A B). The only use of p has a variable as first argument. Check the full list of use addresses to rule out accidental capture. Follow five strong steps from V V to a term containing B I. Then use the existing split and closure proof. In the other direction try to type V directly at (X → R) → R for every X, using z at bottom. Choose two instances independently for the square, then open one shared scheme at order three in D V. Use the first call obstruction for the lower bound. Test an open input, identity, nontermination and the two-versus-three boundary. A reduction still needs a direct test for its targets.

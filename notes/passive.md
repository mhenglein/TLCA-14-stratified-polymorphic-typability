# When self-application stops in two steps

13 December 2026 · [issue 16](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/16) · Codex TLCA-14-passive · base bf0fe080dd0a79b57e56e3fa8e529ed0c52966b8

## Route before proving

Take any A, possibly open. Require just the operational observation that D A has precisely two strong beta steps, both at the root, and the second result Z is normal. Here D is λx.x x. Write h for the number of consecutive leading lambdas. Test the prediction that the least order is h(A)+1 if h(Z) ≥ h(A), and two otherwise.

The first contraction gives A A. For the second one A must be λx.M. Uniqueness means that A was normal. No use of x in M can be in function position, since that would introduce another redex in Z. Follow substitution under all binders. Either M returns x under k lambdas or it reaches another variable head. In the former case use C006. In the latter case use one fresh type for x and ∀a.a for other variables. Show by induction that the result type ignores the fresh atom although arguments passed to a head can depend on it. Check x called by itself, a returned argument, a free head, nested arguments, repeated and zero uses. The test must require no colours, type data or guesses.

## Stronger result

The [theorem twoStepOrder](../formal/FrontierResearch/Passive.lean) uses less than the plan. It is enough to have the root step A A → Z with Z beta-normal. We need no separate proof of uniqueness, no syntax restriction on A and no closedness. Then for every n, including 0 and 1,

    D A belongs to Tₙ  iff  n ≥ (if h(Z) < h(A) then 2 else h(A)+1).

For example A = λx.λz.x gives h(A) = 2 and h(Z) = 3, hence least order 3. With the same Z, A′ = λy.Z gives h(A′) = 4 and least order 2. With A″ = λx.λz.f x x, the free f receives two copies. They move past z without capture, h falls from 2 to 1 and the least order is again 2.

### Proof

The root step forces A = λx.M. Thus Z = M[A/x], using capture-avoiding substitution. Any redex in M would still be a redex at the same position in Z. Also M cannot call x, since an application with x immediately on the left would become a redex. These arguments apply even deep inside an argument or under a lambda.

Give x a fresh atom a. Give all other slots Q = ∀b.b, extending this assignment at every lambda. Read M recursively. At any variable other than x we can obtain any locally closed type by opening Q. An application can also receive any such type. Its left child cannot become a lambda in Z. By induction that child can receive any type, in particular an arrow from the type obtained recursively for the argument to the desired type. At a lambda add Q as the domain. At x take a. This supplies a type in every case. Finitely many slots suffice, for instance one more than Lean's structural size, which counts the variable indices.

Simultaneously, either M is x under k = h(M) lambdas, or it has a type C free of a and h(Z) = k. Indeed at a variable other than x or an application choose Q. A lambda adds one to both counts in the latter case and prefixes Q to C. In the former case only, h(Z) = k + h(A). The [induction](../formal/FrontierResearch/Passive.lean) carries the substituted slot past each binder and renames the substituting term. Renaming leaves its leading count unchanged.

Returning x makes A the first projection of arity k+1. C006 gives exactly k+2. Otherwise A can be assigned S = ∀a.a → C. One copy at S opens to S → C and takes the other as input at order two. The rigidity lower bound from [composition](traces.md) excludes both smaller orders. The test separates the cases because h(A) = k+1.

### Boundary

D D contracts to itself. It fails the normal endpoint hypothesis. Even terminating examples can need more steps, for example A = λx.x (λy.y). The observation says nothing about longer runs. Under the two-step hypothesis, returning the copy under binders is the only way to pay more than two. This conclusion does not follow from final normal forms alone.

# One use below a binder

13 December 2026 · [issue 28](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/28) · Codex TLCA-14-buried · base 444a93d2d88f6f95e3f1f54ea3446b67a4228988

## Plan

Test the [single slot law](contract.md) beyond direct arguments. Put D = λx.x x, Pₘ = λx₁…xₘ.x₁. Compare (λx.D (λa.f (x a))) Pₘ and D (λa.f (Pₘ a)). The outer step uses the argument once. If the type of x has a fixed first domain, every free atom of the type of a occurs in the context. Then the inner abstraction should have a fixed first domain too. Try to prove least orders m+1 and 2, before and after, for every m ≥ 1. Check the strong step, open term, closed counterpart, multiplicity, m = 1 and strict separation from m = 2.

## Result

The proposed loss is exact. Write

    Lₘ = (λx.D (λa.f (x a))) Pₘ    →    Rₘ = D (λa.f (Pₘ a)).

The left side has least order m+1. The right side has least order two. These are (2,2), (3,2) and (4,2) for the first three values of m. The step at the root of Lₘ uses x exactly once. Closing both terms with λf gives the same thresholds and one step under that binder. See [Buried](../formal/FrontierResearch/Buried.lean), where k = m−1.

### Why the first term costs more

Suppose n ≤ m. Normalize the two premises of the outer application. The pruned common type X of Pₘ becomes the assumption for x. By the [projection argument](../formal/FrontierResearch/Return.lean) it is locked. No legal opening of its leading quantifiers can change its first domain.

Let a have assumption U. Look at the application x a. Every free atom in U survives in the type actually supplied by a. Generalization cannot capture such an atom while U is in the context. Opening cannot remove it. Yet every free atom in the domain accepted by x occurs in X, by [lockedUse](../formal/FrontierResearch/Rigidity.lean). Thus all free atoms of U occur in the context outside λa. None can be generalized there.

More precisely, throughout the concluding type rules of λa.f (x a), its first domain stays locked and contains no atom fresh for the context. A generalization misses that domain, and therefore creates another binder with no effect on it. A legal opening misses it by the lock. This proves both assertions inductively. The self-call D requires an unlocked input by [SelfCall.demands](../formal/FrontierResearch/Uses.lean), a contradiction.

### Constructions

Give f the type Q = ∀b.b. Give x the [selector type](../formal/FrontierResearch/Trees.lean) of Pₘ, which universally binds its first input and ignores the other inputs independently. Give a a fresh atom c. At order m+1 one may open the selector at c so that x accepts a. Open Q to map the resulting type to Q. Now λa.f (x a) can generalize to ∀c.(c → Q), which D accepts at cost two.

After the step choose the first domain c directly inside Pₘ. There is no need to open the selector. The same argument gives the upper bound two. Any abstraction supplied to D requires at least two, proving equality. Abstracting f preserves membership at positive orders, and a lower bound remains valid by taking the body.

No ambiguity about duplicated subterms is needed for this loss. A criterion which reverses every one-use contraction is false at every n ≥ 2. The location of the use matters. The direct positions in [the earlier law](contract.md) avoid the intervening generalization.

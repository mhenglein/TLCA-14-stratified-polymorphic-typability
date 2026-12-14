# A short path can return a different type at every call

14 December 2026 · [Joint comparison test](joint-supply-test.md) · [Limits of a common domain](joint-supply-examples.md) · [Review](../reviews/joint-supply.md)

A common domain for a shared function can lose valid typings. There is
a different rule on a short path. For example at order three

    let f = λx.x Y in let _ = f (δX) in f (δZ)

can return X at the first call and Z at the second, with different
types. Retain the term Y in its original scope. Then the two occurrences
of f can be removed together. This remains correct when a surrounding
term also uses X Y, which would make the common-domain test reject for
unequal arities.

## Rule in any context

Fix j ≥ 0 and n ≥ j+2. Write δ for an unused abstraction and a local
binding for the corresponding unreduced redex. Take

    let f = (λx.x R₁ … Rⱼ) in M

where each Rᵢ is an arbitrary untyped term in the binding scope. It may
use outer variables shared with the other Rᵢ or M. It cannot refer to x.
Require **every** occurrence of this f to begin a first application
f (δʲ A). The payload A may contain further such calls, be open under
intervening binders or start with more abstractions. The application may
have additional arguments. Allow zero occurrences and j = 0.

In M replace each indicated call by its recursively treated payload,
leaving all other variables, applications and abstractions intact.
Call the result M′, removing the binder of f from the indices. Replace
the entire displayed term by

    let _ = R₁ in … let _ = Rⱼ in M′

with fresh unused binders and capture avoidance. In particular if j = 0
this removes a shared identity function. It does not matter whether
the arguments have a common origin. The [syntax](../formal/FrontierResearch/JointSupplyShortRun.lean#L18)
checks indices under all lambdas, including lambdas inside a payload.

**Theorem.** The terms [have the same typability in every one-hole
context and the same full-machine answer](../formal/FrontierResearch/JointSupplyShortExact.lean#L60).
The surrounding term and all the Rᵢ may be completely outside the
graph fragment. This equivalence alone does not decide such a term.

## Proof

Use [contextual conversion](../formal/FrontierResearch/Drop.lean).
It suffices to transform any reduced typing of the selected subterm,
with a well formed environment, into a derivation at the same type
of a term which reduces to the proposed replacement. The surrounding
derivation can be rebuilt first. Strong subject reduction then applies
to the whole term.

**Forward.** From the supplier typing [extract](../formal/FrontierResearch/JointSupplyShortKeep.lean)
a type Dᵢ for every Rᵢ. Invert application along the spine of x and
remove the unused assumption for x from each argument derivation.
All these typings live in the same environment. Wrap the *original*
term in unused bindings retaining the Rᵢ. This preserves the result
type. Under the wrappers, contract the original redex and then the
designated first calls. The supplier sends exactly j arguments into
the unused lambdas, leaving the payload. Induct on the occurrence
condition, shifting the supplier when entering a lambda. This also
treats nested calls. The wrappers ensure no side term is lost.
This implication needs no order bound.

**Backward.** Invert the unused bindings to recover the Dᵢ and a
derivation of M′ at the given type. When unwrapping a reduced
application, recover the body at its actual domain, remove the unused
assumption, then replay any outer quantifier rules. Choose α fresh for
the whole environment and for all Dᵢ. Give the supplier the single type

    ∀α. (D₁ → … → Dⱼ → α) → α

Both occurrences of α matter to the level. The deepest one has j+1
arrows above it, so [opening costs j+2](../formal/FrontierResearch/JointSupplyShortArrow.lean).
Shift the receiver derivation under this assumption. At any designated
replacement with type B, first reinsert calls recursively in the payload.
Give its j unused abstractions the types D₁,…,Dⱼ, open the supplier
at B and apply it. This restores B in that scope. Ordinary application,
abstraction and outer quantifier steps preserve the construction.
Discharge f once and apply to the generalized supplier. No comparison
of B across distinct calls is needed.

## Composition with the graph

Every replacement strictly [decreases a natural number](../formal/FrontierResearch/JointSupplyShortStep.lean#L75).
Count each variable with weight n+1 and each abstraction and application
with weight one. The supplier's head occurrence alone covers the cost
of introducing j unused binders. The j applications inside the supplier
cover their applications. Processing the receiver can only reduce its
weight. The proof also covers the case with no first calls.

Apply finitely many steps at any subterms. A step survives injective
renaming, so the [collector shift](../formal/FrontierResearch/JointSupplyShortList.lean)
preserves each step. If the resulting entries compile by the two
function rules and local value rule of [C122](../research/claims/C122.md),
the [graph answer is exact for the original entries](../formal/FrontierResearch/JointSupplyShortList.lean#L73).
A [single entry](../formal/FrontierResearch/JointSupplyShortStep.lean#L33)
works without a collector as well. There are finitely many candidate
redex positions at each stage. The weight makes complete search over
step sequences finite. Confluence is unnecessary and unproved. The
executable only takes the explicitly indicated steps, inside out.

## Which side of the bound to use

Take the [shared trial and extra entry](joint-supply-examples.md#sharing-one-function)
with j applications, j delays on both inputs, and X, Z, Y of arities
a,b,c ≥ n ≥ 2. For every j ≥ 0 the two-entry program passes exactly when

    j+2 ≤ n   or   a = b.

For j+2 ≤ n the short rule leaves j retained copies of Y and
`let _ = X in Z`. This and X Y always pass. For j ≥ n−1 the parameter
path licenses the demand rule. The two marks at the common position j
must agree because X Y requires X at zero. Equal arities suffice by the
same direct typing as before. The sole arity bound a,b,c ≥ n is independent of j.
[Choice of graph and formula](../formal/FrontierResearch/JointSupplyLength.lean)

With a ≠ b the short step [repairs the false negative](../formal/FrontierResearch/JointSupplyShortBoundary.lean#L71)
at j = n−2. At j = n−1 the replacement would still pass, giving a
[false positive](../formal/FrontierResearch/JointSupplyShortBoundary.lean#L83).
Thus the two different rules meet exactly in this family.

The delay requirement is also sharp for this deletion. For 1 ≤ j ≤ n−2
let R₁,…,Rⱼ all be X and call f on δ^(j−1) X. Bind X once to a first
projection of arity at least n. Under that binder the call reduces to
X X. The resulting shared self-application fails by [C006](../research/claims/C006.md).
Keeping all j side terms and returning X passes. The
[checked separation](../formal/FrontierResearch/JointSupplyShortDelay.lean#L33)
uses strong reduction inside the original binder before supplying the
projection. Independent copies of the projection would not justify it.

## Try it

Use `["short", f, [R₁,…,Rⱼ], M]` for the displayed binding. The body
of the supplied function is built with its own fresh parameter. The
command below uses the order-three example with an extra X Y.

```sh
slots='{"X":3,"Z":4,"Y":3}'
entries='[["short","f",["Y"],["let","_",["f",["X"]],["f",["Z"]]]],["X","Y"]]'
python3 scripts/joint_supply.py 3 "$slots" "$entries"
mkdir -p work
(cd formal && lake build FrontierResearch.JointSupplyShortDelay)
python3 scripts/joint_supply_certificate.py 3 "$slots" "$entries" > work/ShortExample.lean
(cd formal && lake env lean ../work/ShortExample.lean)
```

The solver reports `ACCEPT`. Compare `terms` with `residual` in the
generated proof. The constructor proof `steps` connects them, and
`verdict` concerns the original term. See [the replay](joint-supply-examples.md#run-and-verify)
for the distinction between a checked verdict and a timed run.

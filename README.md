# TLCA 14. Stratified polymorphic typability

**The full question remains open here.** We prove strict inclusion at every order and an exact threshold for one infinite family.

## Shared projections

Let Pₘ take m arguments and return the first. Form any tree T using only occurrences of x and application, with at least two leaves. Then (λx.T) Pₘ first works at order **m+1**. The grouping and number of uses make no difference. For example, both (λx.(x x) x) and (λx.x (x x)) need order four when applied to the first projection on three arguments.

[Three-page proof](output/pdf/projections.pdf) · [Lean theorem](formal/FrontierResearch/Trees.lean#L129) · [Review](reviews/projections.md) · [Fresh replay](results/projection-check.json)

The [lower bound](formal/FrontierResearch/Return.lean#L145) applies to every body containing a direct self-call of the parameter. The matching upper bound applies to the tree grammar above. We have no matching test for an arbitrary body.

## Finite tables

This earlier result is an exact representation. Its admissibility conditions still encode typing operations.

[Four-page paper](output/pdf/tables.pdf) · [Lean theorem](formal/FrontierResearch/Tables.lean#L262) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) · [Verification](docs/reproduction.md)

**Fix the order n before seeing the term.** Build a sequence of finite tables. At each stage, evaluate the unannotated term using only lookup, membership and finite unions. The term is typable at order n exactly when some stage returns a nonempty result.

For example, `(λx.x x) (λy.y)` first becomes typable at order 2. One link changes both ends of an arrow together. Order 1 can expand a leaf but cannot change the shape of an arrow. [Executable example](formal/FrontierResearch/Tables.lean#L288) · [Lower bound](formal/FrontierResearch/Low.lean)

## What the proof covers

- [The table equivalence](research/claims/C005.md) holds for all natural orders and finite terms, including open terms. The evaluator takes no type assignment or marking. The [path note](output/pdf/paths.pdf) gives the intermediate graph criterion and the proof about unused quantifiers.
- Lean checks both implications and executes the evaluator. The finite construction of the table rows and the increasing sequence of stages are mathematical arguments. Lean specifies the compiler noncomputably. There is no bound on the required stage.
- The [source audit](sources/README.md) distinguishes the displayed rule from the contradictory order-one converse. The journal full text was unavailable. The [review record](reviews/tables.md) describes the independent readings and limits. No priority claim or external endorsement is implied.

## Run the proof

With Lean 4.33.1, Lake and Python 3.11 or later, run

```sh
python3 scripts/check_formal.py
```

No mathlib is needed. [Clean checkout receipt](results/projection-check.json) · [Axiom inventory](formal/audit.json) · [Current state](STATE.md) · [Research index](research/INDEX.md)

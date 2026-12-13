# TLCA 14. Stratified polymorphic typability

**Open here.** We have an exact finite-table representation. Its admissibility conditions still encode typing operations. The [current investigation](research/approaches/A005.md) asks what the use of an argument forces at each order.

## Finite tables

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

No mathlib is needed. [Clean checkout receipt](results/tables-check.json) · [Axiom inventory](formal/audit.json) · [Current state](STATE.md) · [Research index](research/INDEX.md)

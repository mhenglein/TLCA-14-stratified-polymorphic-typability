# Marked paths for stratified polymorphic typability

[Four-page paper](output/pdf/paths.pdf) · [Lean theorem](formal/FrontierResearch/Closure.lean#L115) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) · [Verification](docs/reproduction.md)

For the rule displayed in TLCA 14, a finite lambda term is typable at order n exactly when it has a finite marking with two properties.

1. Each leaf marked for substitution lies below fewer than n forks in that elimination.
2. After merging children forced equal, the graph has no conflicting labels, cycles or paths to forbidden leaves.

The marking records where the quantifier steps occur and which paths change. It supplies no replacement types. A fixed marking is finite to check. The theorem gives no bound on the search for one.

For example, `(λx.x x) (λy.y)` first becomes typable at order 2. The function occurrence needs both ends of an arrow changed together. At order 1 an arrow keeps its shape. [Worked proof and lower bound](formal/FrontierResearch/Low.lean)

## Check the proof

With Lean 4.33.1, Lake and Python 3.11 or later, run

```sh
python3 scripts/check_formal.py
```

No mathlib is needed. [Clean checkout receipt](results/paths-check.json) · [Axiom inventory](formal/audit.json) · [Current state](STATE.md) · [Research index](research/INDEX.md)

The [paper review](reviews/paper.md) explains the scope and objections. The [source audit](sources/README.md) distinguishes the displayed statement from its contradictory sentence about normal forms. The 1994 full text was unavailable. No priority or external acceptance claim is made.

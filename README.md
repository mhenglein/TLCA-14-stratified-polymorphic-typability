# TLCA 14 · A terminating test for stratified typability

[Read the paper](output/pdf/local.pdf) · [Edit the LaTeX](paper/local.tex) · [Lean proof](formal/FrontierResearch/ContactLocalExact.lean#L46) · [Reproduce](docs/reproduction.md) · [Independent readings](reviews/local.md) · [Original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html)

**For every order n ≥ 2, a finite lambda term is typable exactly when one branch of the following experiment reaches safe silence.** This includes open terms. The [proof](research/claims/C034.md) also covers order one under the [displayed TLCA rule](research/problem.md).

Let I = λz.z, D = λx.x x and P = λy.λz.y. Both D I and D P reduce to normal forms. At order two D I passes and D P fails. D P passes at three. The [worked proof](output/pdf/local.pdf#page=9) explains why sharing the argument makes the extra binder matter.

## The experiment

1. Give each binding an address. Run every argument and body, even those that ordinary evaluation would discard. The two uses of x in D share an address.
2. Record calls and requests to copy them. Give each message a counter computed from the order and the [distinct addresses](research/claims/C033.md) that matter after launch.
3. Take the first request that can act. Try every legal answer. When a call splits, its children get smaller counters.
4. A quiet branch wins if call paths end and no private name is visible too deep. If all branches close, reject. A [finite tree](formal/FrontierResearch/ContactLocalTotal.lean#L70) then accounts for every failed reply.

The [machine](formal/FrontierResearch/ContactLocalRun.lean#L40) never guesses types or colours and never computes a global deadline. The proof assigns each branch a strictly decreasing number. A separate argument shows that the counters always leave a successful route for a typable term.

This is an auxiliary machine that can inspect uncalled bindings. [Ordinary beta observations](research/claims/C018.md) can miss distinctions that it sees. Fixed-order inference was already reported by Giannini and Ronchi Della Rocca. The [source notes](sources/README.md) explain the discrepancy at order one and the limits of the 1994 journal comparison. We make no priority claim.

## Try it

With Lean 4.33.1, Lake and Python 3.11 or later, run from the repository root.

```sh
(cd formal && lake build FrontierResearch.ContactCheck && lake env lean --run LocalCheck.lean 2 a l a 0 0 l 0)
```

This checks D I at two. The first number is the order. Use `a f x` for application, `l t` for abstraction and `0` for the nearest binder. Replace the last `l 0` with `l l 1` for D P. The [checker](formal/LocalCheck.lean) explains which [proved shortcut or search](formal/FrontierResearch/ContactCheckExact.lean#L33) decided the input. [More examples](results/local-cli.txt)

```sh
python3 scripts/standalone.py
```

This builds and replays the decision and [rejection certificate](formal/FrontierResearch/ContactLocalTotal.lean#L79) theorems in one file with Lean core alone. Add `--emit Local.lean` to save a new copy. For the full [audit](results/local-formal.txt) run `python3 scripts/check_formal.py`. See the [clean source receipt](results/local-check.json), [standalone log](results/local-standalone.txt) and [proof map](formal/README.md).

## What the bound means

At two there are at most three replies per contact. The [position bound](research/claims/C035.md) is doubly exponential. Search may still be impractical. An interrupted search gives no verdict. The [measurements](experiments/records/E002.md) below exclude shortcuts.

| Input | Order | Layers inspected | Incoming positions | Result |
| --- | ---: | ---: | ---: | --- |
| I I | 2 | 5 | 5 | Accept |
| D I | 1 | 89 | 380 | Reject |
| D I | 2 | 42 | 444 | Unfinished |
| D I | 2 | 43 | 481 | Accept |
| D D | 2 | 120 | 816 | Unfinished |

The default checker rejects D D immediately. The paper's single-path time estimate is a mathematical argument. Lean proves the layer and position bounds.

## Papers

Build the current paper with `tectonic -o output/pdf paper/local.tex`. The [build instructions](docs/reproduction.md#paper) cover all papers. The sources use standard packages and include their references directly.

| Paper | Editable source | PDF |
| --- | --- | --- |
| **Local bounds for stratified polymorphic typability** | [local.tex](paper/local.tex) | [Read](output/pdf/local.pdf) |

<details>
<summary>Earlier papers and milestones, including the independent colouring theorem</summary>

| Paper | Editable source | PDF |
| --- | --- | --- |
| Rejecting before the search | [early.tex](paper/early.tex) | [Read](output/pdf/early.pdf) |
| When to stop the contact machine | [cutoff.tex](paper/cutoff.tex) | [Read](output/pdf/cutoff.pdf) |
| One successful run suffices in stratified polymorphism | [contact.tex](paper/contact.tex) | [Read](output/pdf/contact.pdf) |
| Sharing under interruption in stratified polymorphism | [game.tex](paper/game.tex) | [Read](output/pdf/game.pdf) |
| Sharing a beta step through a projection | [sharing.tex](paper/sharing.tex) | [Read](output/pdf/sharing.pdf) |
| What can a reduction observe? | [observation.tex](paper/observation.tex) | [Read](output/pdf/observation.pdf) |
| What a self-call reveals | [operations.tex](paper/operations.tex) | [Read](output/pdf/operations.pdf) |
| What can one use cost? | [single.tex](paper/single.tex) | [Read](output/pdf/single.pdf) |
| The exact order of a shared projection | [projections.tex](paper/projections.tex) | [Read](output/pdf/projections.pdf) |
| Bounded colours and forbidden walks for stratified polymorphism | [walks.tex](paper/walks.tex) | [Read](output/pdf/walks.pdf) |
| Finite tables for stratified polymorphic typability | [tables.tex](paper/tables.tex) | [Read](output/pdf/tables.pdf) |
| Marked paths for stratified polymorphic typability | [paths.tex](paper/paths.tex) | [Read](output/pdf/paths.pdf) |

The [colouring theorem](research/claims/C007.md) is separate from this proof. The [earlier overview](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/431c6b1eb47f238a44a999e0542c768a05e0d71b/README.md) gives worked examples of the previous results.

</details>

Codex developed the proof, checker and paper. Three separate Codex readers reviewed the work. [Cite the exact revision](CITATION.cff) and credit the original authors separately.

[Project state](STATE.md) · [Claim index](research/INDEX.md) · [Proof and measurement notes](notes/local.md) · [Sources](sources/README.md)

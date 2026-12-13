# Testing the smaller cutoff and early rejection

13 December 2026 · [Proof and examples](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/3649ac6b686156a4d6127443843d24339d182ee5) · [A011](../research/approaches/A011.md) · [Source scope](../sources/README.md)

## Reproduce

With Lean 4.33.1 and Python 3.11 or later, run from the repository root.

```sh
(cd formal && lake build FrontierResearch.ContactEarly && lake env lean --run EarlyExamples.lean)
python3 scripts/early_isolation.py
python3 scripts/check_formal.py
```

- The [example program](../formal/EarlyExamples.lean) checks the formula on three inputs, then executes the negative branch and positive controls. [All 22 lines matched](../results/early-run.txt). Each early negative checks both the preview and the complete Boolean. Passing a preview by itself does not establish a positive answer.
- The [isolation script](../scripts/early_isolation.py) starts in a fresh temporary project with only the 14 local modules needed for the driver. It verifies that types, typing and policy are out of scope and compares all output lines. It then adds only the imports needed for the full theorem, 95 local modules in total. Graph, structural and colouring decision declarations must be absent. In [the recorded output](../results/early-isolation.txt) the unknown identifiers come from successful `#check_failure` instructions. The small-order graph corollary moved to [Tables](../formal/FrontierResearch/Tables.lean), so even incidental graph imports are gone.
- The [clean checkout](../results/early-check.json) and [formal log](../results/early-formal.txt) cover all 133 repository proof modules, 1,070 exact axiom sets and fresh kernel replay. The executable uses bare terms and natural numbers. The non-executable proof uses typing and the contact invariant. Independent of colouring does not mean independent of all earlier proofs.

## Observations

The [earlier direct search](cutoff.md) gave no answer in five seconds per case for D I at order one, D P₂ at two and Ω at two. The new 22-line suite took 0.641 seconds in a single local run including Lean startup after building its imports. This includes actual early rejection of those three cases, a loop at order 1000, a buried loop, an erased loop and a hidden loop exposed by one beta step. These different runs are illustrations. They do not estimate a general speedup. At order two D I is positive and passes the filter. The [previous scan](../results/cutoff-run.txt) ran that case to acceptance. The new proof of agreement covers it without another expensive search.

| Input | Order | Old exponent | New exponent | Outcome |
| --- | ---: | ---: | ---: | --- |
| I I | 2 | 90 | 7 | Complete acceptance at ten |
| D I | 1 | 28 | 2 | Immediate rejection |
| D P₂ | 2 | 144 | 13 | Immediate rejection |
| Ω | 2 | 162 | 17 | Immediate rejection |

For the last three rows the new algorithm skips evaluating the power. The formula is a comparison only. On a miss the search can remain infeasible. For instance, one step misses (I (I D)) D. [Lean verifies](../formal/FrontierResearch/ContactEarlyTests.lean) both the miss and rejection at two steps. Neither preview time nor intermediate term size has a claimed small worst-case bound.

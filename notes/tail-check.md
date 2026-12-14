# Checking late and ignored inputs

**Outcome.** [C112](../research/claims/C112.md) proves the direct test for all these lists. [Article](../output/pdf/positions.pdf) · [Review](../reviews/positions.md) · [Clean verification](../results/positions-check.json). The dated note below records the original stage of work.

14 December 2026 · [#252](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/252) · [base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/aaa2ea2ab8ca2a9285ab68626a2c04f5ddbd637f)

Use [the earlier short-call theorem](../research/claims/C104.md) to type the reviewer's list [r x, r y, (δ x)y] with s=n=2, then prove that the guard stays off at δ x. Check the old missing-pair examples and threshold through their prior theorems. Independently implement the finite propagation on raw trees, checking differences as soon as comparisons are added. Verify against known families, invalid inputs and empty lists. This implementation is an illustration, separate from the Lean proof.

## Result

[The guard proof](../formal/FrontierResearch/TailCheckGuard.lean#L26) numbers r,x,y as 0,1,2 and the three entries in preorder starting at 3,6,9. The third operator is at 10. If it required position zero, the two calls of r would give equal heights to x and y, but the last comparison would make them unequal. The earlier theorem supplies an independent positive typing. [The other Lean controls](../formal/FrontierResearch/TailCheckExamples.lean) check the empty list, both uncovered cases and the sharp threshold for long spines by the previous results. Lean 4.33.1 with one worker checked the two modules and all six theorem inventories with only accepted dependencies.

The [Python illustration](../scripts/positions.py) takes n, s and a JSON list. A string denotes a slot, [t] an unused lambda and [f,t] application. It includes one slot per distinct name. It checks consistency each time an input comparison activates. Both endpoints replay any earlier positions along the new comparison. A conflict or an index beyond the bound certifies failure. Unused additional slots would be isolated. These commands gave ACCEPT, REJECT, then six passing [test methods](../tests/test_positions.py).

```sh
python3 scripts/positions.py 2 2 '[["r","x"],["r","y"],[["x"],"y"]]'
python3 scripts/positions.py 2 2 '[[[["p","r"],"x"],"y"],[[["r",["x"]],"x"],"y"]]'
python3 -m unittest discover -s tests -p 'test_positions.py' -v
```

The suite compares 1,814 valid lists with expected outcomes including [C105](../research/claims/C105.md), [C107](../research/claims/C107.md) and [C108](../research/claims/C108.md), plus six invalid inputs. Counts include repeated terms across orders and arities. These tests alone do not prove generality. The script uses recursive JSON parsing and tree traversal. A resource error gives no verdict.

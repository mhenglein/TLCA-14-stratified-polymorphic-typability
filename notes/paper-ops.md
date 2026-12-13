# Operational paper and revised structural proof

13 December 2026 · [issue 25](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/25) · Codex TLCA-14-paperops · base c95f79177d6545618345b2f33c1f621007184f63

## Plan

Lead with D P₂ and a cost-two term with the same steps and result. State all hypotheses of the arity test immediately. Prove that test from the self-call obstruction, covering open terms and the normal-input condition at two. Prove the returning-call lower bound using the terminal reference on the right spine. Show the independently verified reduction on all eta expansions and the matching construction at each order. Give the general gap an explicit place. Reconcile the structural paper with the new height and list bounds, and distinguish the executable verifier from the ordinary nine-list argument. Inspect the rendered pages, targets and critical readings.

## Result

The [operational paper](../output/pdf/operations.pdf) takes four pages and the [structural paper](../output/pdf/walks.pdf) seven. Tectonic built both without overfull boxes. Inspected all page images and matched the 19 and 37 Lean declaration targets respectively against the sources and PDF link annotations. The proofs linked in the papers are pinned at b90cb554947d76ab4b8b5118883ae46f1a1fc120.

The first reader reconstructed the proof from the question and paper at c4f7f54 before opening Lean. The revision spells out the two induction invariants, the domain argument, level costs and maximal-path convention. A separate source reader checked the definitions. We clarified the body type and shadowing, distinguished pruning observations from reductions and gave the per-vertex and total numbers of bans. The structural paper now pins its link to the revised operational paper.

# Standalone proof

From the repository root run `python3 scripts/check_formal.py` with Lean 4.33.1, Lake and Python 3.11 or later. This requires only this directory and [the script](../scripts/check_formal.py) in their original relative locations. Lean uses its bundled libraries. Run `cd formal && lake build` to build without the audit.

## Reading order

1. Compare [Deriv](FrontierResearch/Syntax.lean#L66) with [the problem](../research/problem.md). See [structural and obstructionCover](FrontierResearch/Support.lean#L75-L87) for the final statements.
2. [Alphabet](FrontierResearch/Alphabet.lean) enumerates the colourings. [Assemble](FrontierResearch/Assemble.lean#L58), [Colour](FrontierResearch/Colour.lean) and [Local](FrontierResearch/Local.lean) draw the links. [Direct](FrontierResearch/Direct.lean#L21) gives the four obstructions. [Closure](FrontierResearch/Closure.lean#L27) defines matching.
3. [Normalize](FrontierResearch/Normalize.lean#L117), [Capacity](FrontierResearch/Capacity.lean#L72) and [Blocks](FrontierResearch/Blocks.lean#L84) provide the uniform bounds. [Colouring](FrontierResearch/Colouring.lean#L107) combines both directions. [Walks](FrontierResearch/Walks.lean), Direct and Support remove the auxiliary witnesses.
4. [Controls](FrontierResearch/Controls.lean), [Low](FrontierResearch/Low.lean) and [Trees](FrontierResearch/Trees.lean) check the boundaries independently. The theorem describes finite colourings and logical walk predicates. The [order-two script](../experiments/order_two.py) is separate.
5. [Beta](FrontierResearch/Beta.lean) models strong beta reduction. [Composition](FrontierResearch/Composition.lean) treats free heads and erasure. [Traces](FrontierResearch/Traces.lean) proves the obstruction. Read [Passive](FrontierResearch/Passive.lean) for the two counts and [Active](FrontierResearch/Active.lean) for normal abstractions at order two.

The [audit](AxiomAudit.lean) checks the exact [per-declaration lists](audit.json). The script replays the proof modules with leanchecker. The only axioms used across the list are propext, Classical.choice and Quot.sound.

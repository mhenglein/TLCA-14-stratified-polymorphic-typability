# Standalone proof

Install Lean 4.33.1 with Lake and Python 3.11 or later. No mathlib or download of packages is required. With this directory and [the checker](../scripts/check_formal.py) in their relative locations, run `python3 scripts/check_formal.py` from the repository root. For the proof without the audit run `cd formal && lake build`.

Start at [characterize](FrontierResearch/Criterion.lean). Compare [the source rules](FrontierResearch/Syntax.lean) with [path masks](FrontierResearch/Mask.lean) and [graph acceptance](FrontierResearch/Graph.lean). [Scope](FrontierResearch/Scope.lean) handles locally closed substitution.

The [audit](AxiomAudit.lean) checks the exact [per-theorem lists](audit.json). The checker replays each listed module with leanchecker. Standard axioms used across the project are propext, Classical.choice and Quot.sound.

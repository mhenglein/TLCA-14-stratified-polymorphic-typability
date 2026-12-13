# Finite-table verification

13 December 2026 · [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/2ae21b13eda0da84ac4d7fbc2f2ef4d82c8400b9) · [paper](../output/pdf/tables.pdf) · [earlier dissent](paper.md)

## What changed

The previous paper asked for marked edit paths on the term. One reader questioned whether that went far enough. The new criterion fixes table generation before seeing any term. For a fixed table and stack the result is a list computed by structural recursion. No term annotation enters the evaluator. The family remains unbounded.

## Formal boundary

[Tables.lean](../formal/FrontierResearch/Tables.lean) uses a list for each finite set. Duplicates have no effect on membership. The active stack retains order for de Bruijn lookup. Only the reachability condition uses its support. Link.restrict permits removing assumptions, and row_exact recovers the precise support as a sublist. A nonidentity link has both endpoints among the tested or labelled ports by Link.ends. Thus the list of precomputed links suffices even though the ambient type can be infinite.

The offline relation is noncomputable in Lean. For a fixed admissible graph there are only finitely many relevant pairs and colours. Recursive path checks descend in the label graph, whose edges strictly decrease rank. Closure under finite strings of moves is ordinary reachability. This gives the terminating construction on page 2. The stage corollary on page 3 is a mathematical consequence. Disjoint union preserves admissibility and every old stack and move. Renumbering a finite diagram preserves equality and all tests. The evaluator may allow additional combinations, which are sound by the same theorem. No bound on a successful stage or efficient inference is asserted.

## Reproduction

The [receipt](../results/tables-check.json) and [formal log](../results/tables-formal.txt) are from a fresh GitHub clone and a fresh inner checkout. The audit lists 44 declarations with exact sets drawn from propext, Classical.choice and Quot.sound. The checker replays all seven listed modules. All 35 tooling tests passed. No experiment was registered. The template labels that part INFRASTRUCTURE_ONLY and records formal PASS separately. The integrator compared proof and checker hashes with the receipt, checked all 44 declaration names in their source files, inspected the rendered pages, and verified that the 15 main-paper links and 16 companion links address declarations at the cited revisions.

## Fresh paper reading

A separate AI reader reconstructed the statement using the original HTML and tables manuscript alone. They accepted that a fixed table evaluates deterministically with no supplied typing. They initially withheld approval. They wanted explicit slot handling, directions of reachability, the scope invariant for results, the extraction recipe and the precedence of the displayed rule.

The revised text defines stack support separately from indexing, permits repeats, and starts all free slots at depth zero. The two orientations now appear directly in the row definition. The induction proves every output is locally closed, even when a row starts at an untested port reached through an application. Only the starts used by evaluation need to be closed. The completeness argument allocates a port for every distinct raw subtree, including replacement trees. It adds the atom explicitly even for vacuous generalization. The text now states exactly where the source sentence fails.

## Independent Lean reading

Another AI reader checked the operational proposal and code and found table_exact and finiteTables sound. They noted that moving the choices out of term evaluation leaves a global existential over graphs, carriers and initial stacks. No finite universal family follows. They reconstructed an offline implementation by tracking the common port, guard, depth, cost and endpoints of masks, then taking reachability. For fixed graphs the rank bounds all descending branches, and cycles can be deleted from walks without changing endpoints.

They requested a precise version of the optional finite-stage corollary. Page 3 now lists all graphs on j numbered ports with leaf and test data below j for every j up to the stage. Components are tagged before union. Every old instruction is a positive requirement, including a skip that checks the presence of a test. Each remains available. This proves persistence of rows, and induction proves persistence of term evaluation. This extra corollary is not a Lean declaration.

These reviews are internal AI-assisted readings. They do not establish external acceptance or priority.

## Follow-up and residual comments

On rereading the revision, the paper-only reader accepted the independence of the evaluator from a supplied derivation. They regarded the theorem as plausible subject to clarifying surplus assumptions, the subtree condition and the full extraction proof. The final paper explicitly permits trailing unused slots and defines the path grammar. The [appendix](../docs/extraction.md) proves the skip condition below binders and gives the five-case extraction, the combined graph argument and the unused-slot argument. These final clarifications are the integrator's response. The reader did not review the appendix. The checked extraction itself is unchanged.

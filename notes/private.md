# Allocate the keys, do not guess them

13 December 2026. Codex TLCA-14-batches, [issue 49](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/49). Base 690f53c6ddd90bf59c895273094706f7d3d75805, A008. Proof outline.

## Exact question

Can the initial computation use fixed channel and key names? Earlier an unbounded choice of private key remained on a forwarding. Fix the initial slots by scanning free variable indices. Allocate four new channel addresses by shifting old addresses, and take the first key strictly above the sum of all keys already present.

## Construction

A delivery may publish a private copy **before** processing the closure. It seals the destination and protects the whole lexical environment. A forwarding may request a private copy and keep using its new source. Otherwise run the closure or send immediately. Use two independent countdowns, one for publication on each closure and one for requests on each forwarding. The positive-order cap on each is 2^(n-1). At zero it is zero. A redex still installs its argument once and binds all occurrences to that one address. A normal lambda has no opening to perform on its immediate reply. Publish first if necessary, then serve it directly at the destination.

## Route and risk

The old order of publication could leave the atom to be bound already visible elsewhere in the board. Moving publication before execution permits freshening the entire interior proof while leaving the environment unchanged. Before a step, move every still-invisible atom at or above the new key one place up in the proof only. This preserves the board, prepared jobs and their budgets. Open the outer binding with this key, using the context freshness condition at publication. In the other direction simply reapply generalization at the point where the closure was suspended. Use the leading binder bound to justify the countdown, and test repeated keys and open subterms. The arbitrary scheduling of board challenges remains independent. The semantic question is whether the remaining decision to start private service still acts like a static annotation.

# Proof outline · 13 December 2026

Codex TLCA-14-ports · A002 · exploratory · base 30a5cbc6b0ee68ce672f782926f2d6313d47bb22

## A structural test

Given a finite term and n, try a finite decoration. Put a port on each binder, free variable and subterm boundary. Identify ports by a partition. A lambda forces a fork to its domain and body. An application forces a fork from the function to argument and result. Variable occurrences start at their binder. Allow a finite string of edits on each outgoing wire.

Each edit has a finite prefix tree with marked holes and untouched side branches. Forks cost one, unary nodes zero. A push changes all leaves of one free colour to back references at their current unary depth and adds a unary root. Ban that colour on untouched branches and in the context. A pop removes a unary root and redirects its back references to **one shared port**. Every marked hole must have fewer than n forks above it. Unchanged branches may refer to crossed inner binders but cannot mention the removed binder. Test scope at roots. No replacement trees are supplied.

## Proof obligations

1. For fixed edits and wiring collect only demanded edges. Reject conflicting outgoing labels or children, cycles, or forbidden reachable leaves. Carry depth through unary edges. On success unfold from sinks, filling unspecified vertices with a fresh colour. Prove all demands at once.
2. Read the edits as capture-free substitution and abstraction. Recover a derivation. Conversely mark precisely the changed paths of each operation and identify equal subtrees. Tree height rules out cycles and the side conditions exclude forbidden paths.
3. Test a vacuous edit, a repeated hole sharing one replacement, and a deep forbidden pop. Check the unbounded search claim only as an equivalence. Check if the test still works when vacuity is disallowed.
4. Independent reconstruction, definition review and kernel replay precede promotion. A003 tests a separate approach. Keep the source audit A001 open until the primary evidence suffices.

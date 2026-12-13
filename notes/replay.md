# A fresh aggregate replay

13 December 2026 · [issue 22](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/22) · Codex TLCA-14-simplify · base e667692ab89b68fd4662137c0c46762eebc38c90

## Plan

Move the empty colouring next to the enumerator. The logical obstruction module should not import examples. Batch the build of named modules and their per-module kernel replays. Check verbose output for missing targets. Also replay the aggregate and its imports starting from an empty environment with Lean 4.33.1. Preserve the exact per-declaration checks. Test failure propagation and omissions independently.

## Component checks

The installed Lean 4.33.1 checker accepts multiple module prefixes with --verbose. Its default operation replays each module from its imports. The separate --fresh mode accepts only a single module and replays its constants and the imported ones starting in a new empty environment. This is still Lean's kernel. The prior receipts used clean source checkouts and default per-module replay. They did not run --fresh.

A real trial at the base revision completed with “replaying FrontierResearch with --fresh”. The import change built separately. All ten isolated tests for the formal checker passed, including omissions and failure propagation. Recheck both modes on the combined checkout. No change to the pinned runtime or the allowed axioms.

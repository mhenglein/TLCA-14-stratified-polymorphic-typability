# Sharing a computation at its binding site

14 December 2026 · [Issue 270](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/270) · Starting revision `9c67fe81043439a05f662383d3c90b9d55166770`

## Route before implementation

Work at n ≥ 2 under the [displayed rule](../research/problem.md). Use the
finite closures of [C118](../research/claims/C118.md) with a different
set of comparisons. The test must operate on the term. Do not run the
local machine as a subroutine. Compare the answers afterwards using
[C034](../research/claims/C034.md).

1. Keep the old list syntax. Also allow a local binding
   `let x = A in B`, meaning exactly (λx.B) A, at any subtree. The supplier A
   is itself an expression in scope and may include other bindings. Give
   A one root. Refer every use of x to that root and compare the result
   of B with the result of the binding. Retain A even when x is absent.
   Read the argument and body from the same reduced application. Conversely
   build the two derivations with one common argument and apply. Prove
   presence, the finite graph bounds and the equivalence for entire lists.
2. Attack shared abstractions which call their parameter. For a spine
   starting at an already shared variable, try rebuilding every application
   at successive suffixes of the same row. An input comparison activated
   before specialization survives, since its destination starts at offset
   at least n. If this works, calls p Aᵢ with different Aᵢ on one common
   head at a fixed depth can share a single input. Use the same argument
   on the body of the abstraction to share the returned computation.
   Keep all side conditions in their lexical scopes. Check where the
   argument breaks on unrelated heads or an intervening lambda.
3. Falsify erasure, independent substitution and unrestricted common-input
   rules. Include compatible controls, actual conflicts and C119. Check
   the exact machine statement in Lean, compare executable examples where
   feasible, check axioms and dependencies and obtain independent review.

The small-projection draft in #267 and #269 is separate. General suppliers
and [Q002](../research/questions/Q002.md) remain open pending a full proof.

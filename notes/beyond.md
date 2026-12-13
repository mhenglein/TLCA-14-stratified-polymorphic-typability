# Beyond projection suppliers

13 December 2026 · #154 · `codex/TLCA-14-beyond` · base `424b53be30375ef46235de81a5772e30bff01858`

## Target

Replace C047's first projection by the non-projection supplier

\[
  S_k = \lambda a\,z_1\cdots z_k.\,a\,I \qquad (k\ge1).
\]

Wrap both payload inputs in one ignored lambda.  The intended box is

\[
 B_k(U,V) = (\lambda p.\,(p\,V\,I^k\,I)\,(p\,U))\,S_k,
\]

with `U = λ_.payload(M)` and `V = λ_.dummy` (or the corresponding wrapped
inputs in the general statement).  `S_k` is not a first projection: after
its first `k+1` arguments it applies the first argument to `I`.

At orders `2 ≤ n ≤ k+1`, apply `Redirect.Step` to the call
`p V I^k` using the one-argument call `p U` as supplier.  The transformed
term has `p U y^k`, and after the root contraction and the final `I` it
contains `U I`, which exposes the former payload.  This should prove the
hard implication `Typable n (B_k U V) → Typable n M`; the converse should
type the box directly from a typing of `M`.  Above the threshold the supplier
can be instantiated at `n ≥ k+2`, giving the precise spectrum
`Typable n (B_k U V) ↔ Typable n M ∨ k+2 ≤ n`.

Controls to check: `M = I` and `M = D D`; no initial C016 swap is available
because `S_k` is not a projection; and, if feasible, every strict reduct is
order-one typable.  This note deliberately records the plan before formal
implementation; claims become established only with checked declarations.

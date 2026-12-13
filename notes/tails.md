# Do two different normal entries ever share the required type?

13 December 2026 · A015 · [Issue 119](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/119) · Codex TLCA-14-tails · base 4ddcd3ebd008e41bea7c3aef028a3b70ea04b5a6

## Route before implementation

Let R(A) count arrows down the result branches, skipping quantifiers. Let L(A) count result arrows in the first domain. Take I = λx.x, V = λy.Pₘ₊₁ and D = λx.x x. Test the existence of one A typing both I and V with D at A → B, for any context, B and n.

1. Expose a reduced typing of I. Immediately below its leading quantifiers an arrow X → Y comes from a variable of type X used at Y. If the end of X is internal to X itself then every external substitution leaves R(X) fixed and R(X) ≤ R(Y). Otherwise X and Y have equal lengths and the same free name at the end. After any common external substitution their result lengths remain equal.
2. Prove the dichotomy simultaneously for two arbitrary uses of the original type of I. At each generalization, absorb each opening into the free substitution. If no opening was made, replace the closed name by a fresh atom for the length calculation. This should also handle quantifiers under arrows. Track the first domain through closing and opening.
3. Self-application needs the length of the function's first domain to be at least that of the original assumption. This rules out the fixed case. In the other case both specialized arrows have domain and result of equal length.
4. At the function use X → Y, V gives a typing of Pₘ₊₁ at Y. Thus R(Y) ≥ L(Y)+m+1. Since X has positive result length, a variable of type X used at Y cannot shorten its first domain. Hence R(X) ≥ L(X)+m+1. But X itself is the argument use so R(X) = L(X)+1. Test m ≥ 1 and the exceptional case m = 0. Check whether m = 0 works at order three via the type ∀a.(a → a) → (a → a).
5. If the stronger conclusion holds, revisit the two-row theorem. This proof would not establish a solution for arbitrary normal entries. Check the original definition, a clean Lean replay, both implications, signed controls and an independent reading before integration.

## Result

The length alternative holds simultaneously for both uses. The argument of the returned call need not be a projection. If the second entry is λy.λx.λz₁…zₚ.x M₁ … M_q with p > q, the two entries cannot share a type accepted by D at **any** order. The arguments may use y. See [Tail.barrier](../formal/FrontierResearch/TailGap.lean). The proof compares the two lengths of the function domain, which is itself the argument use. It has one more result arrow than its first domain, while the returned call would need at least p + 1 − q more.

For a returned projection the exact exception is m = 0 and n ≥ 3, by [Tail.criterion](../formal/FrontierResearch/TailColumns.lean). Consequently [Tail.compareCalls](../formal/FrontierResearch/TailColumns.lean) removes the size guard in C039. At n ≥ 2 accept precisely if the two selected answers agree, n ≥ k + 2, or this exception holds. At k = 3 the unequal answers pass at order three for m = 0, fail for m = 1, and pass for m = 1 at order five. `Tail.controls` checks these cases. The row alphabet is still restricted. The equality boundary p = q requires separate work in [#120](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/120).

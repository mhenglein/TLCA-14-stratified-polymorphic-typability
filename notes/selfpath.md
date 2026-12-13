# Can copying any number of inputs be complete?

13 December 2026 · [#170](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/170) · [path base](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/23517ae9b0d3cdf2ea7e8409c32d9879f6c43803) · Codex TLCA-14-selfpath

## Route before proof

Take D S where S is any normal term. Every erasure of the left side below the first lambda has either a variable or a single application of two variables. There can be no two distinct calls, or a call with a trailing argument. Before any exit all actions therefore give erasures of D S at n ≥ 2. If forward distribution becomes possible, S has been thinned to a constant. D accepts such terms by the ignored-input rule. Descent is harmless and any beta step lifts to the step to S S.

Try to show that S S failing is exactly the condition that even one post-exit term can fail anywhere. This quantifies over all finite paths with any bound. Test S = Pₙ, D, I, and open cases. Do not assume a procedure for testing a whole redex without first exiting.

## Targeted result

[Shape argument](../formal/FrontierResearch/SelfPathShort.lean) · [Main equivalence](../formal/FrontierResearch/SelfPathExact.lean)

For normal S, including open S, and every n ≥ 2, b ≥ 0, some path from D S ends with an exit to a failing term **iff** S S fails. In one direction contract at the root. In the other, if S S passes, every reachable term is an erasure of the original or passes. In particular every exit passes. A put or prefix transfer requires at least two inputs on the target and exchange requires two calls. Even an erased D has neither. Forward distribution is safe because D accepts every typable constant abstraction at these orders.

This also handles arbitrary finite widths. A finite path has a maximum among the numbers of copied inputs. At S=Pₙ, the original fails by [C006](../research/claims/C006.md) and the two projections together pass even at zero. No such path reaches D D since it steps to itself. At S=D failure after an exit is immediate. A sound alarm at the current term could recognize D Pₙ without an exit.

Both modules compiled on Lean 4.33.1 with 15 axiom queries. For nonnormal S a step inside S is itself an exit under this definition. Test an extension restricted to descent or root exits, still permitting arbitrary intermediate interventions inside S.

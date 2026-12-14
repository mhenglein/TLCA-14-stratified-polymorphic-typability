# One selector, many passive entries

14 December 2026 · [#194](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/194) · [Direct block result](differences.md)

## Route before proof

For a graph on m vertices take one m-argument normal form per edge, each with one further observer parameter. Its sole call on the observer is the application indicated by that edge. The empty entry just returns the observer. The receiver H takes one entry and supplies m copies of the first projection Pₛ. At order n≤s, require all entries to work together at H. Compare with the single graph term where one observer sees all applications.

First normalize a common receiver and use the block inversion of #192 on H's body. Since it has a variable head, replay the initial openings at every entry. This gives one vector for every edge. Conversely the upper construction in #192 yields the very same type for all the one-edge terms and the empty entry.

Next test a single closed redex. Inside λp combine all p Rₑ plus the active call p R∅ I… I Pₛ… Pₛ using a fresh observer. Put s−1 identities and m projections on that final call. Supply Pₛ for p. At n≤s replace R∅ by any Rₑ without changing the head type of the active call after its identities. Factor out the m projections as a receiver. Plug Pₛ for p and contract the selector prefix at each entry. Keep the family at a common type by synchronizing the number of steps and corresponding proof normalizations. The program should now have exactly the same typability result as the direct graph at every n≥2.

Test if all proper subfamilies succeed for a cycle, including arbitrary repetitions. Check the receiver and all entries are closed and normal. Verify there is only one initial redex and that its contraction always passes. Limit the negative result to replacing one simultaneous requirement by success on small subfamilies. It does not preclude following an unbounded walk across all the calls.

## Result

For n≥1, [one receiver accepting all the entries at one domain](../formal/FrontierResearch/ManyCallsJoint.lean#L57), the [single redex](../formal/FrontierResearch/ManyCallsBuild.lean#L46) and the direct program agree. Each succeeds exactly when n>s or every closed walk has signed sum zero. The graph must fit m slots. The list may be empty, may repeat and may include loops. Lean uses k=s−1, passes the slots from m−1 to zero and presents observer arguments in reverse list order.

In a normalized proof of the receiver, extract the arguments of r in order. If m is positive its initial arrow is obtained from the domain of the receiver by openings. Replay these same openings at each normalized entry and use the same list of domains in the simultaneous proof. With m=0 there are no constraints. This extracts the heights for the entire graph. Conversely use the vector from the direct proof for *all* entries, with the same observer and result type. Each passive p Rₑ then type checks and the active head returns the empty entry after its identities.

To [force the shared domain](../formal/FrontierResearch/ManyCallsExtract.lean#L74), first factor the projection arguments. Replay their applications on a fresh variable of the type of the active head. The new receiver is a proof device. It adds no redex to the input. At n≤s all calls on p have the same first domain. Change the first argument on the active call independently to each passive entry. Fill p with the supplied selector and [contract in parallel rounds](../formal/FrontierResearch/ManyCallsFactor.lean), normalizing the receiver and all retained entries at each step. This preserves the existence of a common domain even when its type changes.

For any b≥1 take a cycle of b+1 edges and fix s≥n. There is [no bound b](../formal/FrontierResearch/ManyCallsLimit.lean#L14) on the size of a smallest incompatible family, even with a closed normal receiver and closed normal entries. Every list of length at most b drawn from this cycle works for that receiver. Each list may have its own context, common domain and result type. The receiver term may depend on b. The analogous [one-redex obstruction](../formal/FrontierResearch/ManyCallsLimit.lean#L24) disappears after any positive number of strong beta steps. Once the selector is copied, passive calls can specialize independently. The active call needs no openings. Loop-free entries use only ordinary arrow rules and the outer observer can receive a list of different types. With loops, order one still suffices after the first contraction.

The bound concerns testing all sublists at the same receiver. It does not prevent a single computation on the entire graph. The open question is how to recover simultaneous compatibility for arbitrary programs, where the entries and receiver need not have these forms.

# Can the search stop by itself?

13 December 2026 · [#91](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/91) · [#90](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/90)

Use all finite terms, any positive order, the displayed rule and the existing contact replies. The old time limit is a comparison only.

1. Finish all syntax jobs. Give each message a natural depth d initially equal to the distinct-address exponent. Retain only the current labelled board per branch. Select the first demand on the erased board.
2. Consume the selected message. Old survivors keep their labels. For a meeting, a call transmission or a call copy, require d positive. New calls keep d and the new replays get d−1. An intercept can create one empty-key replay at d, even at zero. Other new messages are passive. No demand on a safe board is success. No legal successor is failure. Explore all legal replies if necessary.
3. Try the following proof-only weights. A posted call costs 4·10^d−1. An empty replay costs 10·10^d−2. Other links cost 10·10^d−1. Charge zero elsewhere. Each meeting creates four smaller links. Each branching link creates two calls and two smaller links. Interception strictly reduces the same-depth weight. These inequalities should give totality independently of typing.
4. Erase tags to prove every win sound. For completeness compress once by #90 and bound arrow height by the retained weight count. Track height at the root of each posted call and both endpoints of every link. Child heights fall strictly. In a meeting renaming keys does not change heights. Interception uses equality of the exposed endpoints. This supplies one branch compatible with the bounds.
5. Stress tests should include zero, empty-key replay, intercept and ordinary alternatives, equal roots, silent endpoints, open terms and failed sharing. Bounded or interrupted external tests remain inconclusive. No general claim that the earlier uncapped loss search rejects all negatives.

# Reading the contact theorem

13 December 2026 · [Issue 65](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/65) · codex/TLCA-14-article · proof pin a2135fda5535aba60278d8529f01cceb4c7885d7

## Plan

Start with a pair of conflicting route choices. Give the three equivalent tests immediately and spell out a complete instruction set, including allocation and the asymmetric trigger. Prove soundness by reversing one run. Prove completeness with a common source and receiver allocation, simultaneous replies and decreasing work. Explain how to dispense with the typing used to prove the existence of a strategy. Include a trace, the order-two comparison, the normalization and substitution details and the uniform clock. Proof links refer to the audited source. Test the article separately from the formalization.

## Revision after the first paper-only reading

The first version at 9e1c7142278e218bbe35ffa8192b2382be13cb68 placed the positional policy first. The reader wanted a constructive experiment, a stronger safety argument, explicit quantifiers and small-order checks. Lead with the executable result of [issue 69](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/69). The first four pages give the theorem, rules and argument. Appendices A through E supply the proof details and controls, including the earlier-prefix lemma and the first projection separation. The shortest-deadline rule is now an additional conclusion. A failed budget remains inconclusive.

Tectonic rendered the revision as nine A4 pages. Checked all pages visually, all 51 Lean declaration destinations by name and line at the proof pin, and the linked example files. The paper reports the exact displayed question and no claim of priority. See [the review](../reviews/contact.md) for dissent and follow-up.

## Standalone specification

At cdbb94c72ecbbee91708a9a7e4259926658d8150 the reader accepted the operational interpretation and asked for enough detail to reimplement the executable and audit the proof unaided. Appendix F now specifies occurrence ordering, conflicting posts, replay table reuse, shifting, guards and both budget recursions. Appendices B and D spell out the valuation induction and exact charges. Page 1 explicitly distinguishes positive recognition, the policy and the scope of the source comparison. Rendered ten pages including the four-page core, inspected all pages, verified the same 51 declaration destinations and compared the instructions with the checked definitions. The last paragraph gives the elementary monotonicity argument. The linked Lean result stable asserts eventual success.

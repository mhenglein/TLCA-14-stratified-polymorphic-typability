# Reading the contact theorem

13 December 2026 · [Issue 65](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/65) · codex/TLCA-14-article · proof pin a2135fda5535aba60278d8529f01cceb4c7885d7

## Plan

Start with a pair of conflicting route choices. Give the three equivalent tests immediately and spell out a complete instruction set, including allocation and the asymmetric trigger. Prove soundness by reversing one run. Prove completeness with a common source and receiver allocation, simultaneous replies and decreasing work. Explain how to dispense with the typing used to prove the existence of a strategy. Include a trace, the order-two comparison, the normalization and substitution details and the uniform clock. Proof links refer to the audited source. Test the article separately from the formalization.

## Revision after the first paper-only reading

The first version at 9e1c7142278e218bbe35ffa8192b2382be13cb68 placed the positional policy first. The reader wanted a constructive experiment, a stronger safety argument, explicit quantifiers and small-order checks. Lead with the executable result of [issue 69](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/69). The first four pages give the theorem, rules and argument. Appendices A through E supply the proof details and controls, including the earlier-prefix lemma and the first projection separation. The shortest-deadline rule is now an additional conclusion. A failed budget remains inconclusive.

Tectonic rendered the revision as nine A4 pages. Checked all pages visually, all 51 Lean declaration destinations by name and line at the proof pin, and the linked example files. The paper reports the exact displayed question and no claim of priority. See [the review](../reviews/contact.md) for dissent and follow-up.

## Standalone specification

At cdbb94c72ecbbee91708a9a7e4259926658d8150 the reader accepted the operational interpretation and asked for enough detail to reimplement the executable and audit the proof unaided. Appendix F now specifies occurrence ordering, conflicting posts, replay table reuse, shifting, guards and both budget recursions. Appendices B and D spell out the valuation induction and exact charges. Page 1 explicitly distinguishes positive recognition, the policy and the scope of the source comparison. Rendered ten pages including the four-page core, inspected all pages, verified the same 51 declaration destinations and compared the instructions with the checked definitions. The last paragraph gives the elementary monotonicity argument. The linked Lean result stable asserts eventual success.

## Local freshness after handback

The [final adversarial review](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/70) challenged key reuse in a loose run. The integrator distinguished the local conditions for reading back a success from the global allocation used in the forward construction. See pp. 2, 4, 6 and 7 and [the reasoned response](../reviews/contact.md). No hypothesis or proof source changed. Rechecked ten pages and 52 Lean links at the same proof revision.

This extra calculation uses the existing stable address simulator in [the direct example](../scripts/contact_example.py). Supply explicit loose keys instead of computing blocks for this run only. The jobs never need the unused second block, which can be chosen arbitrarily. The two meetings compare calls on (1, 2) against one common block (3, 4) per meeting. The second such block reuses the first, but its two newly allocated cell addresses are distinct from all earlier ones. Each guard still has to pass. From the repository root run

```sh
python3 - <<'PY'
from scripts.contact_example import Board, I, run
blocks = iter([(1, 2)] * 6 + [(3, 4)] * 2)
Board.keys = lambda self: next(blocks)
run((I, I), [], 8)
assert next(blocks, None) is None
s = Board()
s.post(9, ("T", 1))
s.guard([1, 2], [8])
s.check()
s.guard([1, 2], [9])
try:
    s.check()
except ValueError as exc:
    assert str(exc) == "probe at 9 exceeds 0"
    print(exc)
else:
    raise AssertionError("exposed token was missed")
PY
```

The eight-move trace ended with twelve idle replays, one sleeping transmission and 36 passing probes. In the separate guard test a token at address 9 did not violate the guard on 8. Protecting 9 as well gave `probe at 9 exceeds 0`. This example illustrates local freshness. The general proof is [readProtect](../formal/FrontierResearch/ContactTrace.lean#L23) applied by [Step.back](../formal/FrontierResearch/ContactTrace.lean#L31).

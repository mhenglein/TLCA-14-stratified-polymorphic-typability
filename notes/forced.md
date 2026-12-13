# Can we remove the global choice of equal addresses?

13 December 2026. Codex TLCA-14-batches, [issue 47](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/47), A008. Base e4fc25480db52749d6a996e323a339630a873915. Proof outline.

## Target

Replace the unrestricted channel map in the first [joint machine](batches.md). Keep the same equivalence for every board, and hence for every program. A collision of two calls to one address must actually merge the input and return channels in all pending traffic, not merely expect coincident addresses at the end.

## Contract

Keep the earlier posts. Permit a merge only when a delivery connects endpoints, two calls to one channel arrive, or a visible replay reaches a token or redirects. When connecting a to c and b to d, first replace a by c everywhere, then use the **updated** names of b and d in the second replacement. This handles a = d or b = a. Use fixed fresh addresses for every new channel by shifting old addresses up four. Require traffic at a replay before any action, including a redirect. In a comparison keep one of the two public seals and discharge the other by a replay.

## Route

Reverse the forced merges by composing with the fixed map. Both equalities from a collision hold after this substitution, even if one side coincides with the other. To construct a run resolve any incompatible pair at the same address first. Different constructors or distinct tokens there have no valuation. Two calls force two equalities. Removing one call pays for the merge. Two seals still allow comparison with either key, using a fixed fresh carrier. An enabled replay reaching a token can force the necessary equality immediately. Other replays copy a visible call or seal only, with the same potential as before. No step computes a partition from a valuation.

Test both orders of a collision, shadowed keys, a redirect captured below a seal, the completely idle case and dormant uses under a lambda. Seek a stronger scheduling theorem if it removes additional choices. A choice between private service and direct delivery is a separate issue. A proof for the displayed rule is not by itself proof that the user's operational standard is met.

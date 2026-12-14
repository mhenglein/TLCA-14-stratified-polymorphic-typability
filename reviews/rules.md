# Reading the normalization obstruction

14 December 2026 · [Question #111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111) · [Proof #204](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/204) · [Release #207](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/207)

## What was tested

Exactness on all open and closed terms at a fixed positive order would imply both termination on every member and preservation of membership. With a common bound on two binding distances the implication back from termination then fails on a closed term. The schemes are unconditional ordinary application patterns. Beta and optional selections follow arbitrary binding links.

## Independent attack

The [mathematical reader #205](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/205) objected to inferring a limit on repeated computation from a bound on pattern depth. A rule on D X could send X arbitrarily many inputs. Testing for divergence without preserving membership may also reject D I. The initial proposal in [the note](../notes/opaque.md) required ordinary normal forms to be inert.

We accepted the objection. The [new proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/blob/8e7969ef7c112279474a4359df20335481c4bd4b/formal/FrontierResearch/OpaqueBarrier.lean#L63) allows rewriting inside normal forms. It tracks the contractum through every body step. A generic scheme at the root can be iterated at an application anywhere in its output. If there is no application in the right side, one slot can be changed without affecting that output. These arguments do not require any bound on how often a rule is applied.

## Independent source and formal reading

[Reader #206](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/206) checked the [implementation](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/a94cb1a670c1ccf23f5d3d75cf525141137eade1/formal/FrontierResearch) against [the displayed TLCA rule](https://tlca.di.unito.it/opltlca/opltlcasu21.html), including absent variables, both branches and nested binders. The reader checked the reach and selection lemmas, the two inductions, arbitrary scheduling and the finite-list conclusion. Attempts at k=0 and k=1, vacuity, identity and closed lambda operands, repeated variables, arbitrary right sides and selective steps found no counterexample. This reading was static. In the article's notation Lean `first k` is the projection with k+1 inputs. The journal text remains unverified.

## Independent paper reading

[Reader #208](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/208) began from the TLCA display and then read only the article and cited sources, without opening Lean or earlier reviews. Draft SHA256 `5f14da149281f074a634c5f918a5c19fa8952baf565255527d526cd341754d78`. The reader reconstructed the two projection types, generic matching and both induction measures. They found the proof plausible but could not fully check the compressed inversion, projection and variable replacement arguments.

We expanded the proof of type substitution, inversion by cancellation, survival of deep occurrences and the arrow count contradiction. The revised proof marks the inserted copies, renames binders and spells out the weakening and generalization steps. It defines strong normalization by accessibility even for infinite branching. We rechecked the [cited text](https://arxiv.org/pdf/2312.13270#page=12). Its first page lists both de Bruijn and Nederpelt and p. 12 singles out de Bruijn. The bibliography identifies both references as secondary. The pure single-occurrence simulation in Corollary 6.1 is a paper argument. It makes no transfer claim for explicit substitutions.

Revised SHA256 `3e0fc4f97268df58d4c5946791c4dbaa6fc3f5533ed89805353925a1b80cef75`. The same reader rechecked the revision. The inversion paragraph was still dense, but the reader found the proof reconstructible and reported no substantive counterexample. We applied the final two suggestions, making the possibly empty prefix and the exact type of the second argument explicit. Those wording changes give final SHA256 `c55aeb763b132f6f2d850b552ab02cd32f02efcdf867862a860158153d18a55e`.

## Verification

A clean checkout of [the combined proof](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/8e7969ef7c112279474a4359df20335481c4bd4b) passed `python3 scripts/reproduce.py --formal --output <fresh-directory>` with one Lean worker. We checked the [receipt](../results/rules-check.json), [fresh kernel replay](../results/rules-formal.txt), all 742 source hashes at that revision and the 336 formal inputs unchanged here, excluding the guide. Lean 4.33.1 checked 2,267 exact axiom inventories and replayed 324 modules. All 45 infrastructure tests and E001 passed. E002 timing was unscheduled.

The result concerns strong normalization, with assumptions on open terms too. It leaves lambda-root schemes, holes depending on local binders, conditional steps, unbounded families outside the two-distance restriction and other observations open. It gives no full criterion for [Q002](../research/questions/Q002.md).

[Publication checks](../notes/publication.md) · [Checksums](../results/publication.json) · [Reproduce](../docs/reproduction.md)

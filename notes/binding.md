# Binding observations and exact queries

13 December 2026 · [A013](../research/approaches/A013.md) · [issue 102](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/102) · [proof revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/tree/ae4d748f4e7357f166052dbf28846bf088f17e29)

## Question

At each n ≥ 2, can ordinary strong beta computations alone replace the [terminating test](../research/claims/C034.md)? The qualifier “alone” needs a precise meaning. A function given every detail of the initial syntax can run an arbitrary decision procedure. There is no unrestricted impossibility theorem here.

[C037](../research/claims/C037.md) tests a stronger observation than [C018](../research/claims/C018.md). It includes a label of the binding distance at every leaf in every state, with all exact free occurrences. A repeated use reveals every address, as does use at an available redex. Exact whole normal forms remain visible. [C038](../research/claims/C038.md) adds exact questions at selected positions of the original input. The [paper](../output/pdf/binding.pdf) gives both proofs.

## Attempts and controls

- Counting every binder's uses defeats the former projection example. The first and the last projections differ at that count. The replacement swaps two leaves of one application. Each affected binder keeps a single use. Keeping all links for every repeated binder still misses the swap.
- In the smallest example, U = λa b.b a and V = λa b.a b. D = λz.z z, I = λz.z and P₂ = λa b.a. H = λg.g D I P₂. The [original H V](../formal/FrontierResearch/BindingGood.lean#L41) has a direct derivation at two. Typability of H U implies typability of D P₂ by [subject reduction](../formal/FrontierResearch/Contract.lean#L69), which would require order three. Going one step further invalidates that obstruction. [P₂ P₂ has a simple typing](../formal/FrontierResearch/LinearHead.lean#L114).
- The first receiver draft tried composing step counts and mixed a function-position step with a root address. The integrated proof [uses each actual step](../formal/FrontierResearch/BindingReceiver.lean#L81). The general lifting lemma works uniformly for D and I. The first version of the labelled observation independently tracked a depth and the free leaves. The [shorter version](../formal/FrontierResearch/BindingView.lean#L20) uses all exact free occurrence lists and labels every variable. Those lists already identify every free position.
- Closing the shared-call example with just one eraser can leave the fresh head exposed. Both erasers matter. Once sealed, the varying input is never tested in the actual computation, even if copied by a context. Sharing still forces the typing of the unexecuted call at n ≤ m. The threshold is proved for every m ≥ 1 and n ≥ 2, including m = 1. We make no least-order assertion below two for the new terms.
- Exact labels give the strongest control. With the identity context, an injective labelling identifies the initial syntax. On the other hand [even the adjacent collision](../formal/FrontierResearch/BindingLimit.lean#L121) fails. Invalid or repeated queries cannot defeat the [counting proof](../formal/FrontierResearch/BindingProbes.lean#L104). One query in each differing copy can distinguish these particular replacements. That observation supplies no classifier for arbitrary inputs.

## Verification

From a clean checkout of ae4d748f4e7357f166052dbf28846bf088f17e29 use [the reproduction commands](../docs/reproduction.md#all-modules-and-earlier-results). For just this result, run `(cd formal && lake build FrontierResearch.BindingLimit)`. The transitive source closure has 39 project modules, including six new files and no contact machine or colouring modules. The proof uses the source typing rules, the projection and exchange theorems and the structural lemmas for contextual reductions. The observations and probes themselves do not run a typing test.

The clean run passed all 45 tests, E001, all 1,318 exact declaration audits and fresh kernel replay of 177 modules. The proof inputs did not change during publication. The 46 new theorem audits comprise 12 with no axioms, 4 with only `propext`, 11 with `propext` and `Quot.sound`, and 19 with those two plus `Classical.choice`. Both public theorems use the last set. [Full source receipt](../results/binding-check.json) · [Kernel replay](../results/binding-formal.txt) · [Independent objections and resolutions](../reviews/binding.md). The optional benchmark E002 was outside the acceptance suite. Paper and release records follow the proof revision.

## Publication

At [60349a4](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/60349a4e8589c1873e6cd6a82c917f75be7d18e6) the [editable source](../paper/binding.tex) built from a clean git archive with cached Tectonic 0.17.0. Poppler 26.11.0 found the same five pages, text, URL sequence and 72 dpi rendered pixels as the [distributed PDF](../output/pdf/binding.pdf). The PDF SHA-256 is `ef1838b420558cf209c8c6eee942438d0029fa000a7c7191eb294c703b372bb9`. Every page was inspected. All Lean declaration links were checked against the named line at the proof pin. See the [other thirteen papers](archive.md) and the [build commands](../docs/reproduction.md#paper).

## Interpretation

The [original question](https://tlca.di.unito.it/opltlca/opltlcasu21.html) asks for a characterization. It puts no restriction on auxiliary objects. This note tests an additional requirement. It strengthens the project’s negative result and leaves the operational solution unchanged. The [source comparison](../sources/README.md) still applies. A renewed search for the authors, stratification and contextual terminology supplied no basis for claiming priority.

The next question is whether one can characterize membership by reductions together with a principled operation on exact binding links. The [exchange law](../research/claims/C016.md) makes the hidden test explicit, but [testing each forced call separately](../research/claims/C017.md) does not suffice. A useful new proposal must explain the shared compatibility condition as well.

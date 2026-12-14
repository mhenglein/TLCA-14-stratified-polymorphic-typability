# Review of simultaneous constraints at local bindings

14 December 2026 · [Issue 270](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/270) · [Claims and scope](../research/approaches/A036.md) · [Ordinary proof](../notes/joint-supply-test.md) · [Worked cases](../notes/joint-supply-examples.md)

## Scope and comparison

Base `9c67fe81043439a05f662383d3c90b9d55166770`, local branch
`codex/tlca-14-20261214`. The main result is
[JointSupply.agreement](../formal/FrontierResearch/JointSupplyDirect.lean#L62)
for a successful compilation, n ≥ 2 and outer arities at least n.
The criterion leaves both arguments of a redex in the same joint test.
A local supplier can be any admitted expression. The two additional
rules for λx.B have explicit hypotheses. The proof reads back the
displayed rule in [the approved question](../research/problem.md).
No change to that question or to the existing proof interfaces.

[C034](../research/claims/C034.md) already decides unrestricted terms.
[C118](../research/claims/C118.md) already contains the finite closures
and the mixed arity case. Its lists lack an internal binder with a
used parameter. The [inclusion](../formal/FrontierResearch/JointSupplyInclude.lean)
is an equality of the old and new sources after embedding and a logical
equivalence of tests on that range. The new comparisons, scope proof
and conflict apply to internal sharing, including a function using its
parameter. This is distinct from shortening the outer first projections
in [#267](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/267)
and [#269](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/269).
No code from those draft branches was integrated. The general question
in [#111](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/111)
and [#268](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/268)
is open. The comparison concerns the repository and its drafts. It
makes no historical priority claim.

## Independent readback and changes

Three separate Codex readers reviewed source. The integrator ran the
combined builds and tests. The [chronological record](../notes/joint-supply.md)
keeps the earlier attempts.

* At `88cf1ba` the readers checked the fresh atom substitution, the
  terminal and bare-domain arguments and the four-slot counterexample.
  The order threshold alone did not show that the **same forced graph**
  still failed at the next order. `1c3185e` adds
  [pathSharp](../formal/FrontierResearch/JointSupplyThreshold.lean#L87)
  and tests the weaker delay bound. At j = 0 the two delays in the
  two calls both have exponent zero. The final statement includes this case.
* At `5c97fa8` one reader checked necessity and sufficiency after
  removing the representative first argument. The provisional environment
  is conditional. Every actual use supplies its own witness by the
  argument induction. The absence invariant survives the two scope
  extensions. Both invocations on the receiver use a proper subtree.
  In reverse the proof constructs one arrow for all calls, then removes
  the spare index by restriction. A second reader checked that padding
  cannot activate any operator and that the conflict proofs extract
  the mark from the actual argument. They found no proof gap.
* A third reader checked the Python compilation, lexical scope, closure
  and certificate generation at `5c97fa8`. Inferring a common head from
  the actual calls avoids copying an argument across a binder. Choices
  can still grow exponentially. The work queue and synchronous comparison
  share graph construction in some tests. Their agreement alone would
  not validate the translation.
* At `1ce427a` the three readers checked the written theorem, example
  families and evidence respectively. We clarified the universal
  quantifier over supported input openings, the scope of the first
  argument test, the trigger at operator offset zero and the dummy
  assumption. The simpler positive typing in the notes uses the same
  type on all skipped inputs. The Lean derivation may use other skipped
  domains. Both assign the selected first domain and result as required.
* At `1e93ffd` the graph reader checked the separate proof of
  [balance](../formal/FrontierResearch/JointSupplySecond.lean#L20)
  and the positive control without X Y. Two readings must agree on
  **all** slot marks and heights. Long flags can differ. The ordinary
  activation calculation is explanatory. The checked theorem proves
  balance by combining readings and gives the second closure exactly.
  It does not need an enumeration of the active edges.

## Checks and limitations

The [test commands](../notes/joint-supply-examples.md#run-and-verify)
use deterministic inputs. There is no sampling seed in the evidence.
[The labelled replay](../results/joint-supply-check.json) pins the
source and SHA-256 hashes at `5ff0748f924d426a91b86543133ee6eaaa298e62`.
Python 3.13.13 and Lean 4.33.1 checked 70 cases. The Boolean machine
propositions all passed with the three standard axioms. The 19 checks
by reduction include all 16 direct and extra-entry cases and the three
higher-order boundary examples. The same 70 answers and certificate
hash were obtained at `126479b` before the extra balance proof.

The nine direct machine attempts use five seconds per term and
`lean -M 512 --run`. The empty list, a variable and a local binding
returned true. The other six timed out. The remaining 61 are NOT RUN
by direct execution. An interrupted execution is UNKNOWN. The actual
proofs use [C034](../research/claims/C034.md) through the agreement
theorem. They are proofs of full-machine answers, without an independent
execution for every term. Python's two failure diagnoses are tested.
The generated Lean verdict certifies acceptance or rejection of the
emitted term. A user should still compare that term with the intended
input. No verification of Python or general runtime bound is claimed.

The [13 tests](../tests/test_joint_supply.py) cover old lists, both
failure modes, shadowing, calls under local binders, a chained path,
independent short uses, discarded inputs and the two guard failures.
One early expectation for f (f (δX)) was wrong. Feeding the result
back loses an arrow. The regression checks rejection and the additional
delay that repairs it. Each review change was followed by retesting
the affected examples. The entire test and audit inventories cover
the combined tree.

[Q002](../research/questions/Q002.md) remains open. In particular,
independent openings of a shallow domain can share an atom with the
result. The [next example to preserve](../notes/joint-supply-examples.md#both-numerical-guards-matter)
requires two different instantiations of that atom.

## Combined verification

At `5ff0748f924d426a91b86543133ee6eaaa298e62` the [formal check](../results/joint-supply-formal.txt)
passed on 510 modules and 3,100 audited declarations, including all
178 new theorems in 36 modules. Of the new theorems 18 use no axioms,
34 use only `propext`, 70 use `propext` and `Quot.sound`, and 56
also use `Classical.choice`. Every named inventory was checked against
Lean, followed by module replay and fresh kernel replay of
`FrontierResearch`. The older proof sources were unchanged. With the
new records in place, `python3 scripts/research.py check` and
`python3 scripts/check.py --experiments --receipt work/checks.json`
passed. The latter ran 69 unit tests and E001. E002 was not scheduled
by the experiment manifest. The labelled joint examples are run by
the separate replay command above.

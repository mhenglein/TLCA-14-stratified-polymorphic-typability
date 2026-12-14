# Sharing a computation at its binding site

14 December 2026 · [Issue 270](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/270) · Starting revision `9c67fe81043439a05f662383d3c90b9d55166770`

This is the chronological record. The [final test and proof](joint-supply-test.md)
and [checked examples](joint-supply-examples.md) supersede the intermediate
conditions on the number of delays and the location of a representative call.

## Route before implementation

Work at n ≥ 2 under the [displayed rule](../research/problem.md). Use the
finite closures of [C118](../research/claims/C118.md) with a different
set of comparisons. The test must operate on the term. Do not run the
local machine as a subroutine. Compare the answers afterwards using
[C034](../research/claims/C034.md).

1. Keep the old list syntax. Also allow a local binding
   `let x = A in B`, meaning exactly (λx.B) A, at any subtree. The supplier A
   is itself an expression in scope and may include other bindings. Give
   A one root. Refer every use of x to that root and compare the result
   of B with the result of the binding. Retain A even when x is absent.
   Read the argument and body from the same reduced application. Conversely
   build the two derivations with one common argument and apply. Prove
   presence, the finite graph bounds and the equivalence for entire lists.
2. Attack shared abstractions which call their parameter. For a spine
   starting at an already shared variable, try rebuilding every application
   at successive suffixes of the same row. An input comparison activated
   before specialization survives, since its destination starts at offset
   at least n. If this works, calls p Aᵢ with different Aᵢ on one common
   head at a fixed depth can share a single input. Use the same argument
   on the body of the abstraction to share the returned computation.
   Keep all side conditions in their lexical scopes. Check where the
   argument breaks on unrelated heads or an intervening lambda.
3. Falsify erasure, independent substitution and unrestricted common-input
   rules. Include compatible controls, actual conflicts and C119. Check
   the exact machine statement in Lean, compare executable examples where
   feasible, check axioms and dependencies and obtain independent review.

The small-projection draft in #267 and #269 is separate. General suppliers
and [Q002](../research/questions/Q002.md) remain open pending a full proof.

## Second route after the first comparison proof

At local commit `34721a2` the common head rule worked, including different
arguments at the same depth. It does not cover unrelated argument heads.
Nor can we merely require one common input everywhere. For example, at
order three λx.x y can return independent results on δz and δ²z.

Put p = n−2. Suppose the parameter of λx.B gets at least p+1 inputs at
one occurrence anywhere in B. Try to allow unrelated arguments δ^p A
at all calls, including p=0. Peel the generalizations on the supplier
before looking at the calls. If the parameter ends in a free atom, the
observed use bounds its length below. If it ends in an internal reference,
the length is unchanged at a call. Therefore only its first p domains can
vary. Change those domains on each delayed argument to restore a common
input. Read B at this very input and pass its result to all calls.
Conversely give the supplier that one input and one result. Use an extra
direct comparison at each call to enforce the common domain. Test a
conflict caused by the supplier itself, and a shorter use just outside
the guard. Keep the first comparison proof as a separate route.

## Second result and boundary to check

For p = n−2 the second route works. The same direct closure even decides
a single entry without the observer. For j=p+1 take slots X, Z, Y of
arities at least n and put S=λx.x Y … Y with j arguments. Share S in
two calls on δ^d X and δ^d Z, keeping both calls and discarding the first
result. At d=p, agreement of the arities of X and Z is necessary and
sufficient. At d=j the same holds if another entry X Y is retained.
Separate copies of S at d=j always work. With different arities and the
extra entry, a single fixed term passes exactly from order j+2 upwards.
Thus one fewer argument to x would not suffice for the general rule.

Next, try to remove the last of the p delays, for p≥1. A change there
would require a bare free type variable. Specialize it to the universal
type ∀α.α. Try to derive both a mark and a short domain at a position
that the use of x forces long. For a second deletion, test the proposed
failure at order four where the first domain itself begins with an arrow.
Check that it genuinely defeats the proposed graph and has a typing.

## Third result

The proof no longer needs a use test on the raw body. Follow a head
through the compiled body, including across local bindings, until at
least p+1 arguments are consumed. This forces every earlier mark on that
head to be long. A substitution at a type variable fresh for the context
can test this implication even when the original domain has no marks.
Test a short terminal by appending n bottom domains, or a bare free
domain by replacing it with bottom. Both tests give contradictions. This
removes one delay. The resulting rule needs max(0,n−3) delays. The trial
and the higher-order counterexample build for symbolic n.

For the failed further step, put n=d+4. Write W for a type of the slot
w, R for n arrows from W to W, U=W→W and T=W→R. Use slots X,z,w,v with
arities n,n+1,n,n. Share the following function, reading superscript d
on an argument as d repetitions.

    f = λx. let _ = x w^d (δ^(n+1) w) w w in x
    let _ = f (δ^d X) in (f (δ^(d+n) z)) w^d v

Keep z w as a separate entry. The generic input is d W domains, then
α→R, then n−1 W domains, then T. Use that type on both sides of the
supplier arrow and generalize α. Its level is n. Open at W and U. The
shared graph with only d delays incorrectly forces v and z to agree.
The prior stronger condition was sufficient. Its weakening by one is
proved, and the next weakening fails at every order n≥4.

## Checking concrete verdicts

The Python work queue and the older synchronous algorithm agree on the
tested graphs. A first test incorrectly expected f (f (δX)) to pass
for f=λx.x Y at two. Returning the inner result to the common input
loses one arrow. Test the rejection and the repair f (δ(f (δX))).

To check executable answers without trusting a second implementation,
emit a Lean proof about the actual source. First certify the source and
graph by constructors of Compile. On acceptance, supply a finite list of
heights, marks and required positions and verify all comparisons. On
rejection, assume a solution and derive either incompatible height
equations or two different marks at one required position. Use agreement
to turn both kinds of certificate into a statement about the full
machine. Failure to produce or check a certificate gives no verdict.
Keep timed attempts to run the machine separately.

## Fourth route after certificate checks

The first generated certificates passed at local 13166b4. The selected
argument in the demand rule still excludes calls whose inputs all
depend on intervening binders. Try replacing the copy of that argument
with one new unseeded vertex. Require the function to have an actual
first call, detectable by a compulsory comparison to the new name.

* Reading a typing, let a supporting call mean an opening with a marked
  domain, and with a mark at every well formed domain agreeing past the
  delay bound. Any actual argument gives this by domain restoration.
  Assume provisionally that a function without a supporting call cannot
  be used. Strengthen the induction to show that any such input name
  has no comparison to it. Apply this once with dummy rows to prove
  support, and then at the real common domain and result. This allows
  the first call to be anywhere, even inside another function.
* Reading a graph, the free vertex might have no mark. Append n places
  to every height, with a mark of arity n at the old terminal. Old
  heights are positive. No new operator is activated, the new marks
  correspond across all links, and old required agreements are preserved.
  This supplies presence for the old reconstruction.

Keep the common-head rule separate while checking this route. Include a
case with no liftable call and verify that unused functions still cannot
silently pass. No claim of a direct test for every lambda term.

The demand rule now works with no lifted argument. The two passes in
the lower proof are inductions on proper subterms. The first uses
arbitrary rows under the assumption that no support is possible. A
mandatory comparison contradicts that assumption. The second passes
the actual domain and result. The padded rows solve the reverse problem.
The earlier bounds on the order and delays still have their examples.

## Fifth route for the common head rule

For an input with origin (r,d), recover a reading of the spine r with
d arbitrary marked arguments. Compare each call to r at the same depth.
Use this synthetic spine in place of the copied representative. Its
argument vertices have no initial mark. This retains the origin even
when the function returns its input. Check that a real call provides
the reading by following the head path across local bindings.

Make the support condition depend on the role of each name. When it is
a shared head function, support requires that spine, a marked actual
input and the link to the actual input. The same provisional argument
as for unrelated inputs should give a supporting opening. Require use
of both the function and the named origin in the receiver. Infer the
origin by checking the actual first inputs, so the algorithm need not
enumerate unbounded d. Check nested functions, both support conditions
and a case with no liftable first argument. Preserve the previous
route in the history.

The fifth route also works. In the head rule the proof reconstructs
the argument at the common suffix, while each real argument remains
in its own scope. At an application of a known head the proof of support
uses its actual argument and the feedable spine extracted from that
argument. The algorithm infers the root and depth from all such calls.
Both rules now work without lifting a particular call. The head rule
still requires the common origin to be in scope at the binding.

## Sixth route for the second closure

At 1ce427a the example with the extra entry X Y has a checked verdict
but the balance calculation is still an ordinary proof. Try separating
the two entries. Suppose their slot rows agree on heights and every
mark, allowing different long flags. Fill one table per entry. Each
comparison in the combined forest can then use either table locally for
transmission and height. Induct on the first closure to get all marks
in one common array and prove balance on every active walk. No such
argument should prove uniqueness. For the shared trial choose two
slots with separate arities at zero and identical tails carrying Y at
the arity of X. Use their union as a short common result after j
applications. Switch X to long only in the second entry. This would
also check that removing X Y suffices for acceptance at every order in
the stated range. Keep the general agreement theorem unchanged.

This works at 1e93ffd. Balance.together only needs the heights and all
slot marks to agree, with no assumption on agreement of long flags.
Balance.conflictOnly proves the unprobed trial always passes and the
combined forest balances. Its requirement closure passes exactly at
equal arities. The case with a discarded first result therefore needs
the second closure even when the function has a used parameter.

## Seventh route after the short-path counterexample

At 2d1b454 the demand rule has a false negative if a shorter path is
accepted by the same comparison. Try a different comparison for an
entire short path. Put j+2 ≤ n. Take λx.x R₁ … Rⱼ where the Rᵢ are
arbitrary terms in scope outside x. Require every use of the shared f
to begin with f (δ^j A). Keep A locally, recursively doing the same
inside it. Retain all Rᵢ once at the binding in unused local bindings.
Allow j = 0 and zero calls.

Seek equivalence at every surrounding context. In the forward direction
extract typings of the Rᵢ from the original supplier. Keep them outside
the original redex and use ordinary reductions under those bindings.
For the converse read the retained arguments and the erased receiver
in one context. Give f the single scheme ∀α.(D₁ → … → Dⱼ → α) → α,
where Dᵢ is the type of Rᵢ in this context. Check the opening level
j+2. Insert f around each payload top down at its own result type.
Use the preceding graph theorem after these contextual replacements.
Test the boundary on the trial, an identity shared across different
heads, nested calls in arbitrary scopes and a discarded failing Rᵢ.

This succeeds at 9d0eefa, with a weight strictly decreasing even for
zero uses. The delay control at 1e83b93 reduces to X X while X is
still bound once. The new executable tests explicit short annotations
and all 100 certificates pass at b73aa72.

## Combining the two path ranges

In the probed trial, use the short step up to j = n−2. For every
j ≥ n−1 use the demand rule. The application count in its certificate
only needs a lower bound. Check that the single formula is j+2 ≤ n or
equal arities of X and Z, assuming only that each outer arity is at
least n. Include a case where j exceeds all three actual arities.

The combined calculation holds at 7eb518c. The precise formula and
the two different graphs are in [the short path note](joint-supply-short.md).
Unrestricted shared functions remain open. The next variable-domain
test is the [four-slot example](joint-supply-examples.md#both-numerical-guards-matter).

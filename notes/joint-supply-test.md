# A direct test for sharing at local bindings

14 December 2026 · [A036](../research/approaches/A036.md) · [Examples and limits](joint-supply-examples.md) · [Proof map](../formal/README.md#local-bindings) · [Review](../reviews/joint-supply.md)

At order two, let X and Y be first projections of arity two and let Z
have arity three. Consider

    let f = λx.x Y in let _ = f X in f Z

The entry fails. Each call on its own succeeds. The first call matters
even though its result is discarded. The test below stores one input
for f. Both X and Z reach it. Applying x to Y asks for a single arity
there. Replacing Z by another binary first projection repairs the entry.

## Statement

Use the [displayed Curry system](../research/problem.md), with both
branches of an arrow counted in the level and elimination allowed at
level at most n. Fix n ≥ 2. Give each of m ≥ 0 outer slots its own first
projection Pₛ = λx₁…xₛ.x₁ of arity s ≥ n. A program supplies these
arguments once to the corresponding binders surrounding a list of
entries. For entries t₁,…,tₖ the precise term is

    (λvₘ₋₁ … v₀. λc. c tₖ … t₁) Pₛ₍ₘ₋₁₎ … Pₛ₍₀₎

Here c is fresh. The empty list uses λc.c. The Lean [definition](../formal/FrontierResearch/JointSupplyCompile.lean)
uses zero-based indices, stores s as s−1 and shifts terms under binders.
Use ordinary capture avoidance throughout. Write δt for an abstraction
with an unused parameter and `let x = A in B` for exactly (λx.B) A.
There is no reduction or copying step in this notation.

**Theorem.** Choose any successful compilation of the entries by the
rules below. The program is typable if and only if the resulting graph
has consistent length equations and a unique arity at every required
position. Equivalently, the [full machine](../research/claims/C034.md)
returns true exactly in this case. A single entry may also be tested
without λc.c t. [Proofs of both equivalences](../formal/FrontierResearch/JointSupplyDirect.lean)
and [the single entry and inclusion results](../formal/FrontierResearch/JointSupplyInclude.lean)
are checked in Lean.

Before compilation, one may also remove [short paths](joint-supply-short.md)
in any context. At j+2 ≤ n a shared λx.x R₁ … Rⱼ, with each Rᵢ in
scope outside x, can return different types on different calls of
the form f (δ^j A). Keep all Rᵢ at the binding. Keep each A at its call.

The rules retain every [previous mixed list](../research/claims/C118.md).
They also admit used inner binders, including λx.x Y above, which cannot
be made by unused abstraction and application of slots. A local value
may be **any recursively admitted expression**. For sharing a function
λx.B the rules below impose extra hypotheses. Unrestricted suppliers
remain [open](../research/questions/Q002.md).

## Compiling an entry

The following names refer to lexical bindings, including in the
intermediate trees. Fresh names never capture an older one. An ordinary
variable, δ, application and a local value binding translate recursively
to the same constructors. Compile the value before adding its name to
the scope. Keep it once, however many times it is used, including zero.
There are also two intermediate constructors. A box □ is a new vertex
with no initial information. A check `check(D,Q,A)` compares A to the
input D and takes its result from Q. D and Q are names.

For a function binding `let f = λx.B in M`, compile B with x an ordinary
value. Use one of the two rules below for the whole binding. Require
at least one call and use f only as the operator of a first application
f A. Further applications, calls inside first arguments and calls under
other bindings are allowed. Translate each A in its **own** scope.
The compilation of nested bindings follows the same rules.

Compute the *origin* (r,d) on a compiled tree as follows. A variable r
has origin (r,0). An application adds one to the operator's depth.
For `let u = a in b`, keep the origin of b if it names an outer variable.
If it names u at depth k, follow a to its origin (r,d) and return
(r,d+k), provided b has no check targeting u as input. All other cases,
including δ, □ and a check at the root, have no origin. A name is
*mentioned* by a variable reference or as the input target of a check.

* **Common head.** The compiled B has an origin and no check targeting x.
  The compiled first arguments all have the same origin (r,d), with r
  already in scope at the binding of f. Choose distinct boxes in
  `H = r □ … □` with d applications. Compile every f A to
  `let _ = A in Q`. Call the resulting receiver M′. Require M′ to mention
  both Q and r. The entire tree is `let Q = (let x = H in B) in M′`.
  For example, two calls of λq.q q on r u and r v can use this rule
  even if u and v are available only inside their respective scopes.
* **Demand on the parameter.** Somewhere in the compiled B there is
  a subtree with origin (x,k) for k ≥ n−1. Count one path. Separate
  branches with short paths do not add up. The path may pass through
  intermediate bindings as in `let u = x Y in u Y`. Every first argument
  of f in the source has at least max(0,n−3) explicit outer δs. There is no
  delay condition at two or three. Translate f A to `check(D,Q,A)`.
  Require M′ to mention D. The entire tree is
  `let D = □ in let Q = B[D/x] in M′`. D takes the place of the parameter
  in B. Neither the first arguments nor the body need a common result
  origin.

The exact [syntactic relation](../formal/FrontierResearch/JointSupplyCompile.lean)
reserves two indices in the second rule and shifts the receiver to
leave the result index unavailable as a source variable. See also
[Origin](../formal/FrontierResearch/JointSupplyOrigin.lean),
[Acts](../formal/FrontierResearch/JointSupplyDemand.lean) and
[Absent](../formal/FrontierResearch/JointSupplyHead.lean).
These choices can be made by finite search. In the common head rule
one can compile the calls with a provisional result name, retain their
first arguments and then infer the common origin. No depth has to be
guessed without a witness. The [implementation](../scripts/joint_supply.py)
distinguishes the two kinds of source binding by `let` and `fn` and
tries both function rules when necessary. Failure to compile gives
no answer. Any successful choices give the same answer by the theorem.

## The graph

Give each outer slot and each node of the compiled trees a vertex.
At a binding use the value root as the vertex for the new name. Write
u[i] → v[j] to align every position i+d of u with j+d of v for d ≥ 0.
The corresponding equation is h(u)−i = h(v)−j. An omitted offset is zero.
The [rules](../formal/FrontierResearch/JointSupplyRules.lean) at a root b
use the following child roots.

| Tree | Comparisons |
| --- | --- |
| □ | None |
| Variable r | r → b |
| δt | t → b[1] |
| F A | F[1] → b. For every arity s reaching F at zero, add A → F[s]. |
| let x = A in B | B → b. Inside B use A for x. |
| check(D,Q,A) | A → D and Q → b, both unconditional |

1. Mark each outer slot at position zero with its arity. Send marks
   forward along every comparison and backward only at **relative**
   offset d ≥ n−1. Process newly activated comparisons on old marks too.
   For N vertices and S the largest outer arity (use 1 for no slots),
   expand marks only from absolute positions ≤ max(0,N−1)S. Keep
   consequences through NS. Reject inconsistent equations.
2. Require F[0] at each application F A for which F[0] is marked.
   Spread requirements in either direction along a comparison when
   both aligned positions are marked, with no offset threshold. Reject
   if a required position has two different arities. Otherwise accept,
   including the empty graph.

There are only finitely many vertices, positions and arities. These are
the [two closures](../formal/FrontierResearch/MixedCloseRules.lean)
of C118 with new comparisons. No type search or execution of the contact
machine is part of this test. The bounds concern the compiled tree.
We make no complexity claim for finding a compilation.

## Why the graph is exact

A [row](../formal/FrontierResearch/MixedLowerSeries.lean) has a height,
a set of arities at each position and a flag called long at each position.
A mark s at d needs s ≥ n and d+s at most the height. All marks at a
long position must agree. A link between rows requires equal heights,
forward transfer of every mark, reverse transfer from n−1 and equality
of the long flags wherever the source is marked. Links compose and pass
to equal suffixes. At F A every mark s at zero of F requires that
position long and links A into the suffix of F at s. These are precisely
the intermediate obligations of C116.

A [reading](../formal/FrontierResearch/JointSupplySyntax.lean) gives a
valid row to each tree node subject to the links above. Use the **same**
row for a bound name as for its defining root. Seed the slots as in the
graph. Require each box to have some mark. Every node then has a mark,
hence height at least n. The only delicate step is application. A positive
operator mark survives removing one arrow. A zero mark sends an argument
mark past s arrows of the operator, so that mark survives too.

A reading gives a table of positive heights and valid rows by filling
the subtrees in preorder. Conversely the table found by the C118
closures could leave a box unmarked. [Pad](../formal/FrontierResearch/JointSupplyPad.lean)
every row by n, adding a mark of arity n at its old height and setting
long false from that point on. Positive old heights ensure that no
operator acquires a mark at zero. The new marks match across each
link because the old suffix heights agreed. The fixed offsets are at
most one, and an activated offset s fits by validity. Thus padding
commutes with every suffix used in a comparison. Read back the subtrees.
This proves [equivalence with the finite graph](../formal/FrontierResearch/JointSupplyExact.lean).
In particular the imported cutoff applies. On a balanced graph an
activated walk has the same displacement as a simple path, at most
(N−1)S in magnitude. On rejection one more step can reach at most NS.
On acceptance the equations give heights up to common shifts, large
enough for every reached mark. The two closures supply the marks and
long flags of a table. See [C118](../research/claims/C118.md).

### From typings to readings

Use reduced typing derivations with trimmed types as in
[C116](../research/claims/C116.md). In this argument well formed types
have no dangling bound indices. Free type variables are allowed. The
row of a type T has height the number of arrows along its codomains,
ignoring quantifiers. It carries s at d if s ≥ n and δᵈPₛ has type T in
the empty context. Its flag at d says that the corresponding domain has
codomain length at least n. C115 gives agreement at long positions.
At height at least n, permitted opening and generalization give links
from the old row to the new one. The previous variable, unused lambda
and application arguments therefore still work. At (λx.B) A, read
the reduced application and recover the body at the very domain used
for A. Read A once and extend the environment by its row. This retains
all its obligations even when x is unused.

Two facts allow one function to serve several calls.

**A head determines a suffix.** If a tree with origin (r,d) admits a
reading, it admits one at the suffix of r after d, and this suffix
links to the original reading. Prove this by induction on the origin.
An operator mark at the earlier row must reach the use. At arity s ≥ n
the comparison on its argument can be pulled back, since the two
suffixes at s link both ways. At a binding followed through its new
variable, the earlier row can replace the old one throughout the body
by composition. The guard against an incoming check is exactly what
this step needs. The same induction recovers a possible marked input at
each of the d applications, so H can be read with its boxes.
[Suffix lemma](../formal/FrontierResearch/JointSupplyOrigin.lean) ·
[Inputs](../formal/FrontierResearch/JointSupplyHead.lean)

Let D be the row of r after d. Consider **every** opening of f to an
arrow whose input is marked and receives a link from D. Actual calls
meet these conditions. Open the supplier at that arrow, recover
its body and pull the parameter back to D. The body's own origin now
gives one result row Q independent of the opening. It links to every
such result. One supported opening suffices to read H and B. Every
call retains its own argument and can take its result from Q.

**A long path restricts variation.** Put p = n−2 and j = p+1.
A path consuming j arguments forces height at least n+j on the
parameter row and forces every mark before j to be long. Indeed the
final subtree has a mark and the operator comparisons pull back along
the path. The conclusion survives descent to any subtree witnessing the
path. [Demand lemma](../formal/FrontierResearch/JointSupplyDemand.lean)

Before generalization write the supplier arrow as U → V. Each opening
to an arrow has the form Uσ → Vσ, with one substitution for both sides.
Only atoms fresh for the environment can change, and all atoms deeper
than n in the arrow stay fixed. This follows by
[peeling the generalizations](../formal/FrontierResearch/JointSupplyRigid.lean).
By replacing any one fresh atom in the original reduced body derivation
by any well formed trimmed type, demand applies again **whenever the
new parameter row has a mark**. The environment stays fixed.

1. A real opened domain with a mark has length at least n. If the
   terminal of U is an internal reference or stays fixed in that opening,
   U has the same length. Otherwise suppose U ends at d < j. Replace
   the fresh terminal by n arrows with every domain and the final type
   equal to O = ∀α.α. The new domain at d is O and there is room for
   n arrows from d. Hence there is a mark n at d. To see this, retain
   all intervening quantifiers by opening and restoring them, introduce
   the unused prefix, and use the chosen variable of type O at the
   required return type. Its domain has length zero, contradicting
   demand. Thus U has length at least j.
2. Its terminal is now too deep in the supplier arrow to vary. Applying
   demand to the marked opening gives length at least n+j for U itself.
   Counting arrows leaves only the first p domains possibly different.
   For p > 0 the last of these, at p−1, could vary only as a bare free
   atom. An arrow there would put all its leaves too deep, and wrapping
   that atom alone in a quantifier would be vacuous, excluded by trimming.
   Replace the atom by O. Again there is room for the mark n, giving
   the same contradiction.
3. Thus all Uσ agree with U except possibly in the first max(0,p−1)
   domains, retaining the intervening quantifiers. The unused abstractions
   on each actual first argument allow exactly those domains to be
   restored by [domain replacement](../formal/FrontierResearch/JointSupplyShare.lean).
   All arguments can be read at U. Read B at U as well. Its result V
   has height at least n. Generalizing and opening the whole arrow
   gives a link whose suffix after one arrow links V to each Vσ.

[Bottom substitution](../formal/FrontierResearch/JointSupplyLeaf.lean) ·
[Length and agreement](../formal/FrontierResearch/JointSupplyNarrow.lean) ·
[Sharing both rows](../formal/FrontierResearch/JointSupplyShare.lean)

**Why a supporting opening exists.** One cannot simply pick up the
first argument and retype it outside its binders. Instead strengthen
the [induction](../formal/FrontierResearch/JointSupplyLower.lean) on
compilation. A function name has a conditional obligation to supply
the links just proved, conditional on support. Also prove that any
name without support is absent from the compiled tree.

* Common head support consists of possible inputs along the synthetic
  spine and an opening whose marked input receives a link from D.
  The argument induction and the suffix lemma provide both at a call.
* For the demand rule, support consists of an opening with marked
  input and a mark at every well formed trimmed domain agreeing with
  that input beyond the delay bound. Domain restoration in the actual
  scope and the argument induction give those marks.

The [absence invariant](../formal/FrontierResearch/JointSupplyScope.lean)
passes through binders, including the reserved index. For the synthetic
spine, the receiver's mention of r ensures that this construction
cannot introduce a missing name. At a function binding, suppose there
were no support. Use arbitrary valid marked rows for the new positions.
The conditional obligation holds vacuously. The induction hypothesis
on M then forbids the required mention in M′. This proves support.
Obtain the real rows by the corresponding body argument above and apply
the receiver induction again with those rows. Each invocation uses
a proper subtree. This explains why all first arguments can stay local.

### From readings to typings

Use the [model types of C117](../research/claims/C117.md) for the rows.
A link permits changing the type of a derivation to the target model.
Each marked operator demanding a long input has a unique arity s and
uses the model of the suffix after s. The activated comparison supplies
that input. Unmarked operator positions accept the given model directly.
Use ordinary abstraction and application at value bindings.

For a common head, let U be the row assigned to H. Its origin gives
a link from D to U. Each actual argument can be read at D and hence
at U. Type the body at the shared result row Q and use one arrow
model(U) → model(Q) at all calls. For the demand rule use the models
of the input box and body root in one arrow. Each check supplies
the two links needed at that application. Remove the spare index by
restriction. The receiver was shifted past a dummy assumption. Every
old variable still has its old type at the successor index, and the
remaining context is a subcontext. This is [one simultaneous typing](../formal/FrontierResearch/JointSupplyUpper.lean)
including all retained argument subterms.

Finally, unpacking a program exposes the common slot types and every
entry under them. In reverse, supply the projection types as in C117
and give the collector parameter type O. At each step open O at the
arrow from the next entry type to O. This also handles an empty list.
The [full-machine statement](../formal/FrontierResearch/JointSupplyDirect.lean)
follows by C034 at positive order. It proves agreement for every
certified compilation. It does not assert that a particular parser
or work queue has been verified.

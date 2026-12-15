# Whole-term copies

**Outcome, 15 December 2026.** The whole-term proposal still lacks a converse. The [first graph map](../research/claims/C142.md) works from order three. The [identity construction](../research/claims/C143.md) handles order two as well. See the [final paper](../output/pdf/copies.pdf) and [limits](../research/approaches/A041.md). The original route and its repair follow.

15 December 2026 · A041 · #274 · exploratory route at b5a6ca331b42b0b8f5727960a71862eddccc4621

Take each original subterm, its operator and operand if it is an
application, its parameter and body if an abstraction, its binder if
a variable. Do not contract it. Compare the original with a changed
copy by following questions about arguments and answers from a site.
The same change acts on both sides of any question. The goal is to
derive a contradiction about observations of copies, with no selection
of a set of quantifier positions or type trees.

## First check

Straight copying into all uses followed by an ordinary simple check
cannot be exact. With D = λx.x x and P = λa b.a, D P fails at two.
P P has a simple typing. Keeping every use identical fails in the other
direction on D I where I = λx.x. A rule must explain the extra call
position in P and respect repeated use of a common answer. Even all
four calls separately lose in C019. A common counterexample to one
procedure leaves Q002 open.

## Initial route

Use two different responses to the same original question. Express
dependence by changing a whole copy and checking whether a further
question becomes possible. A change made for the current call cannot
first take effect after n further questions. Earlier choices unaffected
by that change stay available. The test must distinguish simultaneous
changes from independent probes. The converse has to reconstruct
sharing in the presence of several boundaries, without silently
assuming a common input to separate calls.

A difficulty with the first proposal is that assigning arbitrary
responses at every possible probe would just describe the underlying
tree of a type. Writing all possible short disturbances into the test
would also bring back the colouring. I have no direct converse for
this proposal. Is avoiding every choice compatible with polynomial
time? The following route studies that question.

## Hardness route before formalization

15 December 2026 · [#274](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/274) · [#275](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/275)
· exploratory argument, checks pending.

For each fixed n ≥ 3 reduce graph 3-colourability to membership in
the displayed calculus. Use constraints on ordinary lambda terms,
with no machine, colour assignment or inference call during the
translation. The graph colours below are three ordinary vertex colours,
unrelated to the alphabet in C007. A successful reduction would rule
out polynomial-time direct tests unless P = NP. It would leave the
unrestricted question and complexity at two open.

### The terms

Use I for identity and P for the first projection of arity n.
Write [M | N] for the redex returning M and checking N, and M ∧ N
for the C130 meet at k = n−1. With the usual binding conventions
all displayed expressions are pure untyped lambda terms. Under one
outer lambda binding o, supply P separately to m variables p_i.
Collect the following local checks together by applying a fresh
parameter to them under a lambda, as in C131. Write

    b_i = p_i o I ... I         (n−1 copies of I)
    L(F) = λx.[I | F(x)].

A repeated b_i means a new copy of that expression, with the original
variable links. For every i include

    p_i L(x ↦ x o)
    (b_i ∧ L(x ↦ x U)) I       for U = p_i and U = λ_.p_i.

In the remaining tests use a fresh name for every binder, even at
two uses of one slot. At the indicated dots insert one term to check.

    Outer(i, x, ...) = p_i (λx.[I | ...])
    Inner(i, y, ...) = b_i (λy.[y | ...])

For a Boolean assignment c let true mean outer. The three tests are

    ¬c_i ∨ ¬c_j         Outer(i,x, Outer(j,z, x o ∧ z o))
     c_i ∨  c_j         Inner(i,y, Inner(j,w, y ∧ w))
    ¬c_i ∨ c_j ∨ c_k    Inner(j,y, Inner(k,w, (b_i ∧ L(x ↦ [x y | x w])) I)).

For each vertex give it three flags and a helper h. Require at least
one flag by h ∨ a and ¬h ∨ b ∨ c. Forbid pairs of flags at a vertex
and the same flag at adjacent vertices. Conversely take h = ¬a.
This works for isolated vertices, the empty graph, repeated edges and
loops. All three tests have constant size at fixed n, apart from the
indices. The output has linear constructor count and polynomial bit
size in an explicit vertex and edge listing.

### Reading every typing

Normalize to a trimmed proof as in C007, using only the normalization
lemma. At shared slot p_i the first domain B is fixed by the projection
lock. Thus p_i U requires U at B, even under new binders. A use of b_i
at an arrow must come from opening B. To see this, replace o in that
one call by a fresh variable of type B, replace p_i by its supplier at
the same assumption, and contract the projection. Freshness for the
old context implies freshness for B. The meet in each calibration
therefore uses one instance A → R of B, with I at A and x at A
applied to U.

For a type let its length count result arrows, ignoring universals.
A variable at length at least n has that same length at all uses.
Hence the two U have lengths H and H+1 for one H ≥ n. The first check
opens B generically to an arrow whose first domain A permits x o.
This A has an arrow after any leading quantifiers. Otherwise a free
atom cannot act as operator, and an internally bound terminal with
no arrow remains arrowless at the two calibrations, contradicting I.

For an arrow scheme S mark it if the terminal leaf of its first domain,
following only results, is bound by a leading quantifier of S.
Opening outer binders cannot change this property of a nested arrow
scheme, by avoidance of capture. With no mark at S the first domain
retains its length and any final free name at every opening. With a
mark, in a lambda typed at S that domain ends at a fresh atom absent
from the surrounding context. These claims concern the generic
abstraction before its final generalizations.

Declare i inner if the first domain of B is marked. Otherwise declare
it outer. In this latter case each calibration at A → R fixes the
first domain length of A to the corresponding length of U. Since I
has type A, opening A generically exhibits a use of a parameter of
that long length, so the length of A is respectively H+1 and H+2.
Thus B itself is marked. This argument forces a choice even if other
parts of the types contain arbitrarily many arrows and quantifiers.

Two outer tests now give x o and z o with distinct terminal free
names, so the first meet fails. Two inner tests give y and w with
distinct terminal free names, so the second meet fails. In the third
test (now applied to I, to expose a common bare arrow exactly as in
the two calibrations) with i outer, the two uses of x have the same terminal behaviour
in their first domain, since that domain cannot change its terminal
by opening. They cannot accept y and w ending at two distinct fresh
names. A fixed final name survives further openings and cannot be
generalized past the corresponding assumption. These are the three
forbidden Boolean rows. Repeated indices still give fresh local names.

### Building every satisfying typing

Let O = ∀a.a. Assign o type O and take the following choices for B.

    outer   ∀a.(a → a) → (O → O)
    inner   (∀a.a → a) → (O → O)

The outer choice costs three and the inner costs two. Supply each P
at B followed by the usual n−1 independent ignored inputs returning B.
The calibrations can use the actual type of U for a in the outer case.
The inner case handles both calls separately. For the first meet a
non-outer occurrence lets x o return either requested type. In an
inner test on an outer slot open at O so that y can be used at any type.
In a true ternary clause with i outer, at least one of y and w has
type O and both can be used at the other's type. Open b_i at that
common choice. With i inner the two uses of x are independent. In both cases the common arrow takes I. The version at 301e163 used the meet without this final application. The extra input makes the inversion uniform with the calibration terms.

### Verification obligations

Formalize the term translation and equivalence in Lean. Check K₃ and
K₄, repeated indices, the height and freshness arguments and n = 2
separately. Audit direct dependencies independently of the machine
and C007 colouring. Distinguish the mathematical complexity argument
and prior graph result from the kernel theorem. Require independent
source and paper review before integration. Do not infer that every
structural characterization must simulate search.

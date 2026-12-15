# Three shared identities

**Outcome, 15 December 2026.** The [final construction](../formal/FrontierResearch/CopiesChain.lean#L24) binds the initial predecessor once to cover even an empty group. [C143](../research/claims/C143.md) and [C144](../research/claims/C144.md) give the results for all n ≥ 2. [C147](../research/claims/C147.md) gives the least order for each fixed term. The proposal below predates those changes.

15 December 2026 · #277 · A041, continuation of #274 at 0b440fb. Proposed argument before formalization. Keep #275 separate.

The two scopes of #275 cost three arrows. Use the change in the
number of result arrows instead. The new test only needs two.
Let n = k+1 with k positive. Count result arrows through all leading
universals. Let I be the identity. Use the ordinary untyped meet from
C130 at k, and write [u | v] for the redex returning u and checking v.

## Construction

Bind o outside the entire term. Write D_j for j lambdas returning o.
Allocate three separate slots f per vertex, each supplied I by the
ordinary lambda block. Collect the vertex and edge terms in one row
(C131). A vertex with slots a,b,c contributes the following single entry.
All three nested dots return their predecessor.

    (a ∧ λx.[D_n | (b ∧ λy.[x | (c ∧ λz.[y | z ∧ (λ_.z)]) D_k]) D_k]) D_k

An edge from v to w contributes f_{w,r} (f_{v,r} o) for each of the
three positions r. No other tests or input data. The edge orientation
does not matter. This construction is linear in the listed vertices
and edges at fixed order, apart from the spelling of indices.

## Required local lemma

If the identity has one shared trimmed type Q, consider any opening to
an actual arrow A → B with |A| ≥ k. Either |B| = |A|, or |A| = k,
|B| ≥ n and **all** bare-arrow uses of Q have those same two lengths.

To test this, inspect the generic abstraction X → Y before final
generalizations. The body is x of type X used at Y. If the result
spine of X ends at a free atom, every use of x ends there at the
same length. No opening targets it and generalization cannot bind it
while x remains in scope. Closing over X → Y then opening preserves
the equality, since both spines have the same leaf throughout.
If the leaf is bound inside X, outer openings leave its length alone.
Thus |X| = |A| ≥ k. The use of x gives |Y| ≥ |X|. Each terminal now
has an additional enclosing arrow, giving level at least k+2 > n
for an outside binder to reach it. Hence both lengths are fixed in
every opening. If |X| ≥ n the use of x already preserves length.
The remaining case gives the stated change. This reasoning must
allow a priori shorter generic X and arbitrary replacement types.

## Reading a graph colouring

At each meet applied to D_k we have one common bare arrow A → B.
Its input has at least k arrows. The newly bound variable has type A.
Its predecessor in the chain must be able to take type B. The
first predecessor D_n has at least n arrows. A variable with this
many or more retains its length on all uses. If no length changes
then z also has that many, making a common type with λ_.z impossible.
Take any slot with a change per vertex. For two changed slots the
inner call on an edge must return at least n arrows and the outer
call accepts only k. Even further openings cannot shorten the result.
Thus the chosen positions form a proper three-colouring.

## Realization

Let O be ∀a.a and T_j(U) a chain of j inputs O ending in U. Use

    A = ∀a.T_k(a),    B = T_n(O).
    chosen slot     A → B
    other slot      ∀a.a → a

Supply I at each indicated type, opening A at O → O for the chosen
one. This costs n. Bind o at O. D_k can take both A and B. In a vertex
use B → B before the choice, A → B at it, then A → A. Each predecessor
fits the exact result. In the last meet use z at B and under the extra
lambda open it at T_k(O). On an edge at most one position is chosen.
If the outer one is chosen use A → A inside. If the inner one is
chosen the outside identity takes B → B. Otherwise both take B → B.

## Falsification and scope

Test clauses with the same slot twice, loops, empty vertex sets, K3
and K4, and the first allowed order k=1. Check the costs of changing
a free endpoint shared by both sides and the preservation of long
length after the inner application. A measured test does not establish
completeness. For the claimed complexity implications check the exact
printed size, binary indices, polynomial construction, prior graph
hardness and separate C007 upper bound. This would rule out a
polynomial-time rule unless P=NP and leave arbitrary #111 open.

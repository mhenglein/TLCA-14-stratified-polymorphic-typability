# From one derivation to one finite table

This appendix expands the completeness direction in the [proof of the table theorem](../output/pdf/tables.pdf#page=3). A derivation is an input to the proof only. The table generator receives the order alone.

## Names and local tests

Use the [syntax](../formal/FrontierResearch/Syntax.lean) of the proof. Alpha-equivalent types have identical raw trees. Denote the port for a raw tree A by p(A). This convention also applies to subtrees with dangling references. Distinct trees receive distinct ports. In this argument, record a label at p(A) only when requested. A recorded fork or box points to the ports of the actual immediate children. Record tests at the port where they start.

The intended filling p(A) ↦ A satisfies every label by construction. A scope test at depth d means that an index i reached after h more boxes must satisfy i < d+h. A colour test excludes exactly the named free atom. Write Z(v) for the scope test at zero. Every context entry and every conclusion is locally closed by [Deriv.closed](../formal/FrontierResearch/Scope.lean#L33).

## One transformation

To push colour x on a type A, let B be A with x closed at depth zero. To pop a type ∀.B at U, let A be B opened with U. In either case label p(∀.B) as a box with child p(B). In a push set U to the atom x and label p(U) accordingly. Require the colour test for x at every entry of the current stack. In a pop record Z(p(U)). These requirements also apply when nothing changes.

Visit the pair (B,A) starting at depth d = 0. In the following recursion B and A denote the current subtrees. Track free x in A for a push, or references to the removed binder in B for a pop. At a leaf the latter means index d. In recursive tests for presence, passing through a box increases d by one.

1. If no tracked leaf occurs, B and A are identical. Record just a skip at their common port. For a push record absence of x. For a pop record scope d. To verify the latter, at any leaf under h more boxes local closure gives i < d+h+1. Absence excludes i = d+h. Thus i < d+h.
2. At a tracked leaf record a hit. B is reference d and A is U. Label p(B) with that index. All right ends are literally p(U). There is no recursion inside U. Since U is locally closed it has the same raw syntax at every insertion site.
3. Otherwise both roots are the same kind of constructor. Record both labels. Recur on corresponding children, incrementing d for a box alone. At least one child contains a tracked leaf. This makes the path predicate inductive with no arbitrary descent through skips.

The recursion descends in A for a push and B for a pop. Induction shows the cost of the pop is zero when absent, one at a hit, unchanged under a box and one plus the maximum at a fork with a hit below it. This is precisely the level in the quantified body. The legal source step supplies the inequality. See [markOpen and markClose](../formal/FrontierResearch/Mask.lean#L72).

## Collecting the graph

For each judgement Γ ⊢ M : A the stack is the list p(Γ) in index order and the desired output is p(A). Record Z on every stack entry. Recursively collect the facts of all immediate premises, then use the appropriate row of this table.

| Last rule | Additional facts | Reason the port is returned |
| --- | --- | --- |
| Lookup i | None | Slot i is p(A). Reachability is reflexive. |
| Abstract with domain U and body result B | Z(p(U)) and fork (p(U → B), p(U), p(B)) | The body returns p(B) on the extended stack, so the abstraction includes the row of p(U → B). |
| Apply a function of type U → A to a term of type U | Fork (p(U → A), p(U), p(A)) | The two outputs match the parent and left child. The result includes the row of p(A). |
| Generalize x | Push facts above | Freshness in Γ supplies all required colour tests. Append the push to the walk reaching the premise output. |
| Instantiate at U | Pop facts above | The scope and cost checks hold. Append the pop to the walk reaching the premise output. |

Take the union of these finite fact lists. No two labels on one port can disagree because raw constructors determine their children. Structural edges strictly decrease raw tree height. The intended filling satisfies every test, so no propagated test can fail. In particular every skip remains valid after combining graphs. Equivalently assign each port its raw tree size as rank. Choose a spare colour z absent from all colour tests. Propagate only tests satisfied by the raw tree and allowing z. This supplies the [formal graph conditions](../formal/FrontierResearch/Graph.lean).

Run the induction in the **single combined graph**. Every recorded fact is present. Adding facts cannot remove an edge previously justified by positive membership checks. The last column therefore gives the desired output at each node. In the formal proof [decorate](../formal/FrontierResearch/Criterion.lean#L99) records the facts and [table_exact](../formal/FrontierResearch/Tables.lean#L215) establishes the correspondence with the computed list. Port names range over raw trees in this proof, but only finitely many occur. Number them injectively for the finite stages.

Extra trailing assumptions cannot create typability. Dropping unused slots beyond the largest free index commutes with pushing a new local slot. Every lookup used by the term still succeeds. A smaller set of active ports can only admit more pushes, and pops have no stack restriction. Induction on the term preserves every earlier output. The reverse direction needs no padding since initial stacks of all finite lengths are allowed.

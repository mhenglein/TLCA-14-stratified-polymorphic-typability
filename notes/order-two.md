# Nine lists per direction

13 December 2026 · Codex TLCA-14-order-two · base 29211318b448165f320f8c330cb502b7de0fca1f · [issue 12](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/12)

## Question and proof route

Can we check the walk criterion directly at order two with a small alphabet? Use the normalization and finite-colour theorem C007, including the particular colouring produced in the forward proof. In a run of normalized openings from a type with an arrow below its leading binders, each binder must use an immediate child of that first arrow. No intervening binder can occur after the arrow on such a path. There is only a leaf there, so an intervening binder could not have a distinct occurrence. There are at most two leading binders, and if there are two, they mark opposite children. After opening one the other hits the same child as before. An exposed variable head has at most one live binder, compressed into a single opening. Read closings backwards by examining the resulting prefix. These cases yield the nine lists in the script. Each list is allowed by C007, proving the reverse direction. This sharpening is on paper.

## Falsification and verification

Exercise a bare hit, two simultaneous hits, one mark below a unary edge and the two orders of opposite hits. Test open slots, λ binders under a context, mismatched scope, an unused argument, the ordinary redex and both sides of the projection boundary. Check every local extension in the same way, through matching, cycle detection and forbidden endpoints. Incomplete enumeration, timeout or interruption gives no negative verdict.

## Search restrictions

The root needs no list, since all final quantifier rules may be discarded. A lambda starts with a fork so no split is possible. A function child of application ends with a fork so no join is possible. Every other list choice is tried. These restrictions follow from the normalized derivation. A failed check on a partial drawing is permanent. Adding facts can only add identifications, conflicts, tested paths or cycles. Thus pruning a failed extension cannot remove a successful colouring. No depth, step, graph-size or replacement bound is supplied to the search.

## Evidence and limits

Run `python3 experiments/order_two.py`. Input syntax is a nonnegative index (nearest binder first), a singleton tuple for lambda and a pair for application. Output paths use A for argument, F for function and B for body. Each site shows joins first, splits second. The script checks graph links with ordinary equivalence closure and removes vertices of indegree zero to detect cycles. It never constructs types. Stack depth and execution resources still limit this Python implementation. The ordinary nine-list argument uses the normalized witness of C007. Lean checks the larger palette. The four example runs cannot prove the general theorem.

In the first run x x used one root hit on the function. I I used no marks. D I used simultaneous left and right hits for the join on I and the split on the function occurrence of x. D P₂ exhausted its options. It rejected 305,370 partial choices by clash, 282 by forbidden colour and 5 by cycle. These are counts of failed extensions, not counts of full colourings. The independent projection proof predicts both D results. See the dedicated tests for escape and mixed-scope controls. An erased argument is still visited since the syntax tree includes both application children.

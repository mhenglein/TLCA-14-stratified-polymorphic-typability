# One argument for all redexes

13 December 2026 · [Issue 43](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/43) · Codex TLCA-14-only · base 7ce69c850cdacd20429f1dffb719650d5f6d71ba

## Route before implementation

Fix n ≥ 2. Write Pₙ for the first projection on n inputs. Translate the children first. At each original beta redex use [the projection conversion](relay.md) with m = n. It leaves an administrative erasing redex. Replace any such (λw.Y) Z, with w fresh, by (λq.q Y Z I … I) Pₙ with n−2 copies of the identity and fresh q. Its body has a variable as head.

Prove this last replacement preserves and reflects membership in every context. In the reverse direction retain the proof of Z and put it back as an erased input before reducing the whole projected expression to Y. Prove that substituting a variable-headed call for a variable cannot introduce a beta redex and leaves any existing Pₙ argument unchanged. Check the transformer by structural induction on the input. The invariant is about all initial redexes, including under abstractions. It says nothing about redexes created later.

## Result

For each n ≥ 2 there is a [total transformation](../formal/FrontierResearch/Only.lean#L12) of arbitrary finite open and closed lambda terms. Every beta redex present in its output, at any depth including under lambdas, takes **the very same term** Pₙ as its immediate argument. Moreover input and output are beta convertible and have equivalent order-n membership inside every one-hole context. The context may bind free slots of the input. See the [joint theorem](../formal/FrontierResearch/Only.lean#L164). In Lean the compiler parameter is k = n−2, so first (k+1) is exactly Pₙ.

### The second projection

For any Y,Z take fresh w,q. In any context replace

    (λw.Y) Z   by   (λq.q Y Z I … I) Pₙ

with n−2 identities. Both reduce to Y. For the forward typing implication recover Y at the required result type B by contracting the eraser in its normalized proof. Retain the typing of Z. Give Pₙ first domain B and independently quantified ignored inputs as in [the sharing proof](relay.md). Then q accepts Y, Z and the remaining identities. The last result type is B. The proof works at order two by opening each ignored input at its own arrow.

For the reverse direction take the proof of Z inside the call to q. Substitute the actual Pₙ for q. This gives Z some type in the surrounding context, since Z is independent of q. Use that proof to wrap the **entire** right side in an eraser with argument Z. The resulting type agrees with the previous result. Rebuild all surrounding proof rules first. Now reduce the right side to Y inside the eraser, yielding precisely the left side. This proves [both implications](../formal/FrontierResearch/Drop.lean#L142) without assuming a general inverse to beta.

### A structural recursion on the original term

Traverse the children first. Keep variables, abstractions and applications whose original head child is not a lambda. On an original redex use M,A for the transformed body and argument. In [the formula Bₙ](relay.md) replace its eraser by the second projection above. The resulting term is

    (λp.(λq.q M′ (p A) I … I) Pₙ) Pₙ
    M′ = M[x := p A I … I].

The call of q has n−2 trailing identities. The inserted calls of p have n−1 each. Both p and q are fresh. Each local transformation works in every context. Bindings are preserved by capture-free substitution. In particular all affected terms are beta convertible by the common reductions, including inside an outer term. Compose the two transformations after the inductive equivalences of the children. This proves [preservation and reflection](../formal/FrontierResearch/Only.lean#L152). No recursion processes an inserted term.

The compiler preserves whether the outer constructor is a lambda. Every replacement for x inside M′ is headed by p. Thus a variable cannot turn into a lambda at a function position. Under a binder the same argument applies after shifting. Existing immediate redex arguments are closed Pₙ and hence unchanged by substitution. This proves [the shape invariant](../formal/FrontierResearch/Only.lean#L104).

At order two every redex in the output is applied to λa b.a. At each n ≥ 2 the [controls](../formal/FrontierResearch/Only.lean#L175) include the translated D I and exclude the translated D Pₙ. Thus the restriction alone is not sufficient for membership. It concerns the initial tree, not later reducts. Beta convertibility does not imply preservation of typing by itself. The remaining task is an operational membership test on this restricted class, or even just on the image of the transformation.

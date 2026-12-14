# Ordinary patterns at any root

14 December 2026 · [Attempt #209](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/209) · [Mathematical attack #210](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/210) · base 8e7969ef7c112279474a4359df20335481c4bd4b

## Route to falsify before implementation

At order n ≥ 2 admit all pairs of untyped terms as schemes, including variable and lambda left sides. As before take every simultaneous, capture-avoiding instance, close under all contexts and include beta. Allow selective copying as an option. Suppose strong normalization coincides with membership for all terms. Then steps preserve membership and members terminate.

Test at W = (λp.p (λ^j.p)) P where P = λx.λ^k.x and both j,k exceed n and the largest left side. In an order-n proof the first domain E of p would have to type λ^j.p, containing a larger arrow tree than E itself. The beta step and each selective step can instead use two types. The outside link of each operand is too far for any nonvariable pattern. The same observation about the gap j forces distinct slots in a match at p (λ^j.p). A step anywhere from a scheme would also be a step from one of the two open terms

    λ^s.Y             X (λ^s.Y)     (s≥0 and X,Y distinct).

Try forcing both terms to stay put. They are members and have R-normal forms, hence beta-normal forms. Use the [joint selector](../formal/FrontierResearch/Joint.lean) with D and I at a common input. Set m = n−2. Inside λf z₁…zₘ put v = f z₁…zₘ in a hole. A simple derivation types the result as a repeated endomorphism, jointly with I for D. Steps in that hole preserve joint membership since the selector is a term context. By the arity bound it is impossible for the hole to acquire any leading lambda. By the balance lemma a head f must have exactly m arguments.

- For λ^s.Y, substitute v for Y and supply s arbitrarily long constants. Its normal result in isolation has t≤s lambdas and a variable head with q arguments. At this head any other free variable or a parameter returns too many lambdas, since the constants may be chosen after the normal form. Thus the head is Y and q+s−t=0. This gives exactly λ^s.Y.
- For X (λ^s.Y), first take X=λu.v and other slots very long. Its normal form must have zero lambdas, head X and exactly one argument B. Then take X=λa.λ^b.a, Y=v. Supply b+s long constants. After the first b, the test reads B with s arguments. A large enough b excludes X as head of B. Repeat the first argument to force B=λ^s.Y.

If the two normal forms really are syntactically forced, neither generic source can take a step. Thus every successor of W terminates, a contradiction. Check zero counts, the common type at n=2, freshness, substitution under all contexts, the arities of partial copies and the distinction between a nonvariable operand and a repeated variable. This would still exclude only ordinary unguarded patterns as a basis for strong normalization. No unrestricted impossibility follows.

## First checkpoint

Under [termination on members and preservation of membership](../formal/FrontierResearch/ShellRules.lean#L22), [the generic terms stay put](../formal/FrontierResearch/ShellQuiet.lean). This already holds without any bound on the ordinary schemes. The [selector argument](../formal/FrontierResearch/ShellProbe.lean) uses no appeal to the decision machine. [Substitution and leading lambdas](../formal/FrontierResearch/ShellForce.lean) and [actual inputs](../formal/FrontierResearch/ShellSupply.lean) implement both probes.

There is a stronger target than merely bounding the left-side size. [Six literal pattern shapes](../formal/FrontierResearch/ShellCover.lean#L9) cover every possible ordinary step on W. The alternatives include the exact left or right operand in isolation, as well as a nonlinear pattern X (λ^j.X) in the body. This is a necessary condition. It puts no restrictions on the right side beyond the two semantic hypotheses. The first eight modules compiled under Lean 4.33.1 with 60 named theorem reports. The type obstruction, treatment of actual substitutions and the final impossibility are separate steps.

## Pattern obstruction and closed programs

For every j≥0 and n with 2≤n≤k+1 the challenge [fails](../formal/FrontierResearch/ShellFailure.lean#L50). The locked first domain uses strictly fewer arrows than the original assumption. The delayed argument cannot lose any of those arrows. In contrast, [all beta and selective steps](../formal/FrontierResearch/ShellCopies.lean#L67) pass at zero. Under the two semantic hypotheses a [missing pattern](../formal/FrontierResearch/ShellLimit.lean#L8) therefore gives a terminating closed nonmember.

[Exactness forces coverage of every pair](../formal/FrontierResearch/ShellLimit.lean#L18). In particular no collection with a uniform bound on consecutive lambdas anywhere in a left side works, including [every finite list](../formal/FrontierResearch/ShellLimit.lean#L87). The right sides are arbitrary. The bound differs from [the earlier one](opaque.md), which handles unbounded strings of unused binders provided ordinary steps only occur at applications with the stated binding distances. We make no inference that coverage suffices. [Looping on long projections](../formal/FrontierResearch/ShellControls.lean#L72) meets it but rejects members.

[Issue #211](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/211) asks whether open examples are essential. [Exactness on closed inputs already suffices](../formal/FrontierResearch/ShellClosed.lean#L100) for the contradiction. This holds even when all intermediate terms must also be closed. Keep every step with closed endpoints, allow any subset of other original steps and add nothing. Recover preservation on an open edge by wrapping both ends in the same number of lambdas, large enough to close both. To reflect termination, first wrap the source. At every subsequent term wrap the same number of times and fill any remaining free slots with the identity. Every actual step still gives a step, even if it introduced arbitrarily many new slots. This [transfer](../formal/FrontierResearch/ShellClosed.lean#L66) also gives [the closed version of the earlier result](../formal/FrontierResearch/ShellControls.lean#L8).

Targeted Lean 4.33.1 compilation and 103 named theorem axiom reports passed across 13 modules. Independent review, full replay and publication are separate checks. No theorem here excludes conditional rules, higher-order matching with slots depending on local binders, unbounded rule families meeting the necessary condition, or other observations of execution.

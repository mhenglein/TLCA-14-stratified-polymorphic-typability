# Copying a whole prefix

13 December 2026 · [#167](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/167) · dependency [9c18725566e59add98132fe8ff9630b24affc1c9](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/9c18725566e59add98132fe8ff9630b24affc1c9) · Codex TLCA-14-prefix

## Route before proof

Fix n ≥ 1. Choose a redex (λp.M) S where S has at least j+k leading lambdas, j ≥ 1 and k ≥ n−1. Pick two calls to p, one with j inputs and one with j+k. Copy the whole shorter prefix into the longer prefix and keep its remaining k places as one repeated fresh free variable. Copy the reference to p itself along with the inputs. Replace precisely the references to intervening binders by that same free variable. Preserve all other links, shifting at the destination. Work on the original positions simultaneously, even when the calls overlap.

- Compare the types after zero, one, …, j inputs, before any further quantifier rules. Initially they are the same. With d ≥ n arrows remaining, two types already agreeing after d arrows remain aligned under independent prefix openings. Then both applications give agreement after d−1. The inequality holds through the j-th call. After that point mirror the target openings and fill its remaining k inputs by the free variable.
- Carry one whole call out and back under binders. A renaming into a context with the same parameter and a fresh free slot suffices. Preserve every argument proof and its original scope. Show the guard cannot drop to k = n−2 by applying the earlier one-input counterexample under j−1 unused parameters if the construction checks.
- For novelty over distribution try λz a z₁…zₖ t.a (t z) with k = n−1. Supply I as the first input on both calls. In the active call supply V, k identities and one pending I. In the passive call supply U_M and stop. Redirect two inputs together. The pending I allows the active result to expose M. Ordinary contraction leaves the passive t unconstrained, so a direct attack must explain why its shared occurrence matters. Test n = 2 first. Check if erasing the single occurrence of z makes every input pass.
- Do not infer completeness. A supplier that can use an arbitrary input buried under more applications remains a test case.

## First proof checkpoint

[PrefixAgreement](../formal/FrontierResearch/PrefixAgreement.lean) proves that the types reached after j applications agree beyond k further arrows. It allows unrelated choices of openings on the two paths. [PrefixCopy](../formal/FrontierResearch/PrefixCopy.lean) moves the full source call under renaming, then mirrors target openings only for the k discarded inputs. [PrefixStep](../formal/FrontierResearch/PrefixStep.lean) proves preservation at every positive order. The Lean parameter j counts the copied arguments **after** the first. Thus j = 1 in Lean copies two. [Controls](../formal/FrontierResearch/PrefixControls.lean) check the binding of a retained outer variable, a lost local parameter, overlapping sites and a zero-length tail at one.

Four targeted modules compiled on Lean 4.33.1. The 13 axiom queries used only subsets of the permitted axioms. This is a forward implication. Sharpness, application to the supplier using its first argument, independent review and clean replay are separate.

## Sharpness

For every n ≥ 2, write k = n−2. For any j ≥ 0 prefix the projection example of C052 by j ignored lambdas and prepend j identities to both calls. The supplier has j+1+k lambdas and the term passes at n. This follows by j uses of [C056](distribute.md) and elimination of the resulting identity redexes. Copying j+1 inputs and keeping only k holes is unsound. The long call retains its pending identity, which applies the chosen λa.D and exposes D D. Thus shortening the tail by one fails for **every** copied length, even with the arity requirement satisfied.

[PrefixSharp.sharp](../formal/FrontierResearch/PrefixSharp.lean) checks the actual positions, arity, original membership and resulting failure. The single-argument comparison and examples remain in the previous files. The separate question about a supplier that really uses its first input will be tested on top of this proof.

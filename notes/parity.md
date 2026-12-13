# How many binding links must justify one rejection?

13 December 2026 · [#164](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/164) · base [3406594fb60e35efa0bfcc067039942ca06d843e](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/3406594fb60e35efa0bfcc067039942ca06d843e) · Codex TLCA-14-parity

## Route before formalization

Fix n ≥ 2. Start with the first projection and apply successive switches λf x y.f x y or λf x y.f y x. Each switch has two varying occurrences, bound once each to the two nearest lambdas. End with D (selector D I). Show that an even number of swaps leads to D D. Prove the other direction from scratch by giving D the type P → P with P = ∀a.a → a, and threading the two actual argument types through the switches. A reduction to D I alone would not prove membership. Test zero, one and two switches.

Insert this whole term in [the fixed supplier of #160](padding.md). Preserve parity at k = n−1. The two operands are closed normal forms and every immediate reduct passes at one. Apply the collapse theorem to reduce detection to a joint alarm on erasures.

At a positive alarm allow full right syntax and full left syntax except choices between the nearest two binders. Require only that it can be justified by a list of at most r exact left variable positions. Any completion agreeing there must preserve the alarm. A new list can be chosen for every input. There is no computability or uniformity assumption on the choices. All other binder references and free names may be recorded exactly.

For each erased left operand, show there is a family of erasures over all words with common constructors, identical free slots and each varying leaf controlled by at most one bit. It suffices to mirror the same cuts. A list shorter than the word misses a bit. Flip it to get a passing term whose erasure still satisfies the joint alarm, contradicting soundness. Test full erasures, pointers inside holes, and erasing one of the two occurrences of a switch. Give a matching certificate for the parity family if possible. This concerns explanations for alarms in the earlier move system. It gives no bound on an arbitrary analysis reading all links or adding distribution.

## Result

[ParityWord](../formal/FrontierResearch/ParityWord.lean) proves the odd-parity criterion at every n ≥ 2. With h switches the first h bits of w determine the term. The empty word selects D. Each switch flips the selector just when its bit is true. The order-two controls include 0, 1 and 2 swaps and the mixed two-letter word.

[ParityFamily](../formal/FrontierResearch/ParityFamily.lean) allows all left structure and every label free of charge except a reference to index 0 or 1 at depth at least two. A proof can name individual positions to fix those labels too. The entire right operand is fixed. For each actual erasure, repeating its cuts and free names produces an admissible comparison for every other word. An inspected occurrence of the resulting tree depends on at most one bit, even when one leaf is removed from a switch.

[ParityLimit](../formal/FrontierResearch/ParityLimit.lean) proves that **every** certificate forcing any globally sound alarm on any such pair of erasures has length at least h. The proof flips a missing bit and transports the erasures to a passing word. Thus a uniform bound r misses all even words of length h > r at each order, despite arbitrary sound exits and any choices using the whole input. The hypotheses apply only to the joint reason for rejection at the final application. Distributing a parameter, inspecting all links in the alarm or reading a whole binder's list of uses at unit cost lies outside this theorem.

On the promised family one can read the first variable argument of each switch and compute parity. This costs h reads if the family and switch positions are known. It does not show a globally sound alarm with h positions on arbitrary completions. No sharp unrestricted upper bound is claimed. The remaining question is how to exploit unbounded joint information.

Targeted builds on Lean 4.33.1 compiled three modules and all 21 named axiom queries used only subsets of propext, Classical.choice and Quot.sound. Fresh replay and independent review remain separate.

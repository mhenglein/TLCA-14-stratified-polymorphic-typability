# Reading a sequence of binder links

13 December 2026 · Codex TLCA-14-words · [#141](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/141) · base 035a0bbc1a12358073e8db77267f2fe99e29f8e3

## Route before formalization

Question for [Q002](../research/questions/Q002.md). Can an observer that inspects the full binding graph through a compositional comparison still compress a linear piece of the term to a fixed number of bits per node? [C037](../research/claims/C037.md) only forces specific transpositions of two links. The new target is arbitrary lists of links, including shared binders.

1. For natural h and d and choices a(0), …, a(d−1) below h, form λs x_{h−1} … x_0. s x_{a(d−1)} … x_{a(0)}. All h^d inputs have one shape with h+2d+2 nodes. First abstract the entire block. A sequence of closed arguments arrives in descending index order. Prove the application and substitution laws for the whole block.
2. To test a(i) = j, pass a projection selecting slot i, then D to binder j and I to every other binder. Apply the result to D. A hit exposes D D, rejected by [C047](../research/claims/C047.md). A miss should type the unreduced program at one. Give D type E = ⊥ → ⊥ and I type E → E. Give the projection exactly the domains demanded by the successive arguments. Check repeated choices, the last slot, the first slot and unused assumptions. Empty lists admit no test index.
3. In the guarded comparison from [C037](../research/claims/C037.md), set the arity equal to n and use the reader as receiver. Replace a passive hit by a miss while leaving a miss in the active call. In the identical case [C016](../research/claims/C016.md) allows the miss. In the mixed case it exposes the hit. All operational observations agree if the comparison relates the words, even in arbitrary open contexts. Conclude that any compatible comparison sufficient at n must distinguish all words, without assuming that it labels variables independently.
4. Test the boundary on a word with a repeated link and one with a swapped link. Seek a counting statement for arbitrary summaries with a finite alphabet at every node. A limitation on summaries must specify exactly how surrounding terms use them. Exact occurrence pointers and unrestricted joint operations are outside any fixed finite capacity bound.

## Outcome

The bound holds. [WordBlock](../formal/FrontierResearch/WordBlock.lean) supplies and abstracts blocks in reverse slot order. [WordRead](../formal/FrontierResearch/WordRead.lean) checks the shape, size, exact indices and reduction to D D. [WordMiss](../formal/FrontierResearch/WordMiss.lean) types the original application at one for every miss. The answer at any positive order is exactly inequality of the requested indices.

[WordExact](../formal/FrontierResearch/WordExact.lean) proves that a compatible comparison sufficient for membership must refine agreement on every closed receiver when its two inputs are closed normal forms of identical shape. No symmetry assumption is needed. In particular it can relate two words of the same dimensions exactly when every listed index agrees. A mistaken identification gives two closed programs matching in all contexts, but one first works above any chosen projection arity while the other works at two. Controls include the empty list, the single binder, two different links and a repeated link.

[WordCount](../formal/FrontierResearch/WordCount.lean) obtains h^d distinct required summaries, even for an arbitrary global summary of each closed word. With d=h and h=m⁴+2 this exceeds m^(h+2d+2). Here m must be fixed and equal summaries must suffice to identify the terms in the comparison. A fixed alphabet per node on one shape therefore fails if its whole output on that region serves as such a summary. A procedure that can ask external questions depending on the context does not automatically meet this hypothesis. That is the next case to check.

Targeted check from formal with Lean 4.33.1 used `lake build FrontierResearch.WordCount`. The axiom output for all 41 new theorems was contained in propext, Classical.choice and Quot.sound. No search over terms or orders was used.

# TLCA 14. Which terms work at each order?

[Read the paper](output/pdf/walks.pdf) · [Check the Lean theorem](formal/FrontierResearch/Support.lean#L75-L87) · [Original problem](https://tlca.di.unito.it/opltlca/opltlcasu21.html) · [Review](reviews/walks.md) · [Reproduce](docs/reproduction.md)

**A complete operational characterization remains open here.** We have a [structural colouring theorem](research/claims/C007.md) for every term and order and an exact reduction test for an infinite family.

## What two steps reveal

Let D = λx.x x. Suppose D A → A A → Z, with a root contraction at both steps and no redex left anywhere in Z. Count the leading lambdas of A and Z. If the count falls, the least order is **two**. Otherwise it is **one plus the count in A**. This [theorem](research/claims/C009.md) handles free variables and every order.

For a normal abstraction A at order two there is a further rule. If that second step leaves a redex, reject. At order three that rule fails, as [the eta example](notes/active.md) shows. Observing only addresses and the final normal form [loses arbitrarily much information](research/claims/C008.md).

## A small example

Let D = λx.x x, I = λy.y and P₂ = λy z.y. The first two terms in the table both reduce to I. The last two have the same pattern of uses of x.

| Term | Least order | What happens |
| --- | ---: | --- |
| I I | 0 | No marks needed |
| D I | 2 | A single mark on I connects both sides of its fork. The function occurrence of x can split them off together. |
| D P₂ | 3 | The return of the first input through another lambda prevents the same change at order two. Every order-two colouring fails. |

The [projection theorem](output/pdf/projections.pdf) proves this difference for an infinite family. Let Pₘ take m arguments and return the first. Build any application tree T from at least two occurrences of x. Then (λx.T) Pₘ first works at **m+1**, regardless of the shape of T. In particular, [every adjacent pair of orders differs](formal/FrontierResearch/Trees.lean#L129).

## The structural test

For every order, membership is equivalent to a finite colouring that avoids four forbidden walks. The alphabet depends on the order alone.

1. Put one letter from the [finite alphabet](formal/FrontierResearch/Alphabet.lean#L57) on each syntax node. A letter selects short paths on which sharing can change.
2. Draw the [fixed links](formal/FrontierResearch/Assemble.lean#L58) for the letters, term tree and variable bindings. Match corresponding children of matched parents. Each site is a fixed local state. No link destinations are guessed.
3. Reject [four failures](formal/FrontierResearch/Direct.lean#L21) on these links. Matched sites may clash, a descent may return to its start, a ban may reach its own mark, or a reference may escape its scope. Accept if any colouring survives. [Exclusion](formal/FrontierResearch/Support.lean#L84) means that every colouring has a failure.

The hard step is proving that a fixed alphabet suffices even for arbitrary substitutions. The [proof](output/pdf/walks.pdf) removes unusable binders and cancels detours. It then bounds the number and length of the marked paths at each node. In the other direction, matching and acyclicity let us fill all shared sites consistently.

The colours retain bounded information about where quantifiers act. They carry no types, substitutions or names. For fixed order, a witness uses linearly many bits and can be checked in polynomial time. Trying all colourings can still be expensive. The [earlier tables](research/claims/C005.md) used unbounded auxiliary data and gave no finite stopping rule for rejection.

## What is verified

- [C007](research/claims/C007.md) gives the two Lean implications for every natural order. It uses the [displayed restriction](research/problem.md) on variable occurrences in the quantified body. The [source notes](sources/README.md) explain the order-one discrepancy and the unavailable journal text. No claim of priority or external acceptance is made.
- The cost bound and the reduction to nine lists in each direction at order two are paper proofs. The [Python checker](experiments/order_two.py) runs the order-two test separately. The [four examples](results/order-two.txt) are controls. Lean specifies the general walk test as logical relations.
- The paper gives the main argument on pages 1-4, the worked example and costs on page 5 and detailed lemmas on pages 6-7.

With Lean 4.33.1, Lake and Python 3.11 or later, run the standalone proof check from the repository root.

```sh
python3 scripts/check_formal.py
```

[Operational checks](results/ops-check.json) · [Colouring checks](results/walks-check.json) · [Axiom inventory](formal/audit.json) · [Current state](STATE.md) · [Research index](research/INDEX.md)

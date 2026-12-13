# Projection test

13 December 2026 · A003 · base 30a5cbc6b0ee68ce672f782926f2d6313d47bb22 · independent read-only proposal, transcribed by the integrator

## Exact question and assumptions

In the [displayed system](../research/problem.md), set D = λx.x x, Pₖ = λx₁ … xₖ.x₁ for k ≥ 1, C₀(a) = a, Cₖ₊₁(a) = a → Cₖ(a), and Sₖ = ∀a.Cₖ(a). Does the least order of D Pₖ grow with k?

## Method and evidence

Pₖ has type Sₖ by assigning every argument type a and generalizing. Give x type Sₖ. The first x can be specialized to Sₖ → Cₖ₋₁(Sₖ) at cost k+1. The other x retains Sₖ. Abstract and apply. This proves the upper bound by an explicit derivation. The first case is [checked in Lean](../formal/FrontierResearch/Low.lean).

## Failure of a shortcut

A high cost on this particular first occurrence gives no lower bound on other markings. Nor is the normal form sufficient. D I reduces to I I and then I. The first term needs order two and the last two admit order zero.

## Next question

Can a legal pop on a type of Pₖ alter its first domain at order k? Follow a free variable in that domain through the k abstractions to the returned occurrence. Account for all intervening generalizations, especially specialization of the outer type of D. This is an open side question in this record.

## Follow-up

[C006](../research/claims/C006.md) resolves this question. The lower bound uses a width inequality inside the body and an independent argument about the requirement on the domain of the outer abstraction.

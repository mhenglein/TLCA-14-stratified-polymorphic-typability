# The question

For each natural n ≥ 2, characterize exactly the finite pure lambda terms M such that Γ ⊢ₙ M : T for some finite Γ and some T. Include open terms. Seek one structural or operational theorem in both directions. Do not assume that the least order is computable.

[TLCA 14](https://tlca.di.unito.it/opltlca/opltlcasu21.html), submitted by Simona Ronchi Della Rocca in 1994, attributes the question to Paola Giannini and Ronchi Della Rocca. See the [bibliography and scope audit](../sources/README.md).

## Displayed system

Use Curry-style System F. Terms are variables, applications and abstractions up to renaming bound variables. Types are variables, arrows and universal quantifications, also up to renaming. Use ordinary lookup, abstraction, application and generalization (the variable is fresh for the context). At elimination from ∀a.S to S[T/a], substitute any type T without capture, **provided the level of a in S is at most n**.

The level is the maximum of 1 plus the number of enclosing arrows over free occurrences, with empty maximum zero. Count both branches. A quantifier contributes no depth and shadows its own name. Absence takes precedence over the recursive arrow clause. This formulation follows the displayed rule. Check vacuous binders and the asserted small-order facts separately. Preserve any disagreement with the journal version explicitly.

## Target and controls

The weakest target is an exact independent membership condition. Finiteness of the search, minimal types, strictness at every order and normalization bounds are separate questions. Test n = 0, 1, 2, shadowing, absent variables, deep replacements, repeated uses and a reducible closed term. See the [plan](PLAN.md).

# Exact conditions for block transfer

13 December 2026 · [#176](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/176) · [spare lambda](lastslot.md)

## Route before formalization

Fix n ≥ 2, r ≥ 1, k ≥ 0, m ≥ 0. Test universal preservation when the replacement has r copied inputs, k fresh holes and a supplier of exactly m leading lambdas. Expect precisely k ≥ n−2 and m ≥ r+n−1.

* For sufficiency use #175 with n−2 holes, leaving every additional position untouched. Erase exactly those additional arguments to the chosen free slot. Do this inside arbitrary contexts and from simultaneous original positions.
* For too few holes with ample arity, try a supplier returning the application a q under any extra lambdas. Its type can connect the domain of a to the type of q at cost k+3. Abstract r−1 ignored inputs outside the generalization. In two calls specialize to different choices and leave I pending. Copying U_M over V then exposes M even when M is D D.
* For insufficient arity use a projection supplied below r−1 ignored binders. If the copied prefix leaves identities pending, use the last one to expose D. If the target is longer, give the copied term extra unused lambdas. Hide excess leading lambdas if needed behind a simple identity redex, preserving both subjects by a direct derivation and contraction.
* Check the overlap, equality and zero boundaries including n=2 and k=0. Keep the result distinct from a complete characterization of arbitrary terms.

## Result and proof

The proposed boundary holds with no upper bound on the number of erased places. [Change and Safe](../formal/FrontierResearch/TransferBoundSafe.lean) describe the unguarded operation in all contexts, preserving the simultaneous source and target choice. [exactGuard](../formal/FrontierResearch/TransferBoundExact.lean) uses j = r−1. Each necessity direction is a counterexample to universal safety. Neither says that an individual transfer outside these bounds always fails.

1. Factor the target after n−2 holes. The remaining arguments can be erased separately by the old rule for arbitrary free replacements. Shortening the target never changes the source read from the original tree. Apply [#175](lastslot.md) once.
2. A [root counterexample](../formal/FrontierResearch/TransferBoundMask.lean) gives one at every smaller arity. Insert (λ_.N) I after the desired number of leading binders. Both membership implications hold in every context, also after shifting free slots. Failure with more holes implies failure with fewer by the same erasure argument.
3. For too few lambdas put h=n−2. Give p the [first projection](../formal/FrontierResearch/TransferBoundArity.lean) with h ignored inputs, behind j more ignored inputs. Let Q ignore k+1 arguments and return D. Use f (p I^j Q) (D (p I^j I I^(h+k) I)), with f free. The two uses of the projection can select different types at cost h+2. The second one returns P after every identity, where P is the polymorphic identity type. Copy the short call, filling h+k places and leaving the last I pending. The projection discards h holes. Q discards the other k holes and the last I. The surrounding D thus receives D. Step 2 covers every m ≤ j+1+h and k erased arguments.
4. For too few holes use the [supply](../formal/FrontierResearch/TransferBoundTail.lean) from the plan, using D and I directly in place of a split payload. Ignore j initial arguments, then supply λa d₁…dₖ q z₁…zₘ.a q. The body of the redex is f (p I^j D) (p I^j I I^k D). Put B = P → P. The type of q occurs in the domain of a and as the domain for q itself. Its level is k+3 regardless of m, as the result of a is fixed at B. Open at bottom for the first call, using D at bottom → B, and at B for the second, using I at B → B and D at B. Copying the first r inputs now exposes D D underneath all m ignored binders. Step 2 sets the exact arity.

The fifth module combines the results. At order two a one-input copy with zero or nine holes is safe if m=2, but even nine holes fail at m=1. At three even m=12 cannot make zero holes safe. Lean 4.33.1 compiled the five modules in the private dependency directory. The 29 targeted axiom queries used only permitted axioms. This is a statement about one specified operation. Testing a path or a joint property of the whole redex remains separate.

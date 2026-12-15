# Application paths through one use

15 December 2026 · Codex, TLCA-14-scope-path · [#273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273) · base 66ac969 · initial proof outline

Take any order n ≥ 2. Read F for function and A for argument from the root to a hole, crossing no abstraction. Other subterms may be arbitrary. Ask when every such context C and term U admit pulling U out into a fresh binding, preserving membership in both directions. C014 gives all F* and F*A. The last A with a nonempty suffix splits every other path into an outer word and A F^k L, with L either A or F (choose the last nonfinal A).

Use one contractum with a first projection P of length s+1 ≥ n and G = λf.λy₁…yₖ.λx.f x I^s. Supply G P with k identities and pass the resulting identity to a receiver. Pull out P for L=A, G for L=F. Try to type the receiver at a polymorphic identity on the inside, then force a single domain in the expanded term. Test the receiver with an arbitrary payload from the hidden input construction. Pad outer A by I and consume each outer F with one unused receiver parameter. No lambda may intervene on the selected path.

The difficult obligation is AF. Recover the actual type Y of P at g P. Replace P with λx.P(v x) at Y, where v takes and returns the first domain of Y. To justify generalization on the path, show every free atom of that domain was already present in the assumption for g. A naive length argument overlooks short types ending in bound variables. Show they stay short on opening. Otherwise the tail at s+1 is protected by the level bound. In the AA case the projection itself is bound. Tests must include AA, AF at n=2, both boundary lengths, no prefix and both prefix directions.

Test necessity using a rejected payload, even if full transfer fails. A path’s failure is existential over siblings. It does not rule out moves with additional side conditions or settle #111. Require Lean verification, fresh replay and independent readings before promotion.

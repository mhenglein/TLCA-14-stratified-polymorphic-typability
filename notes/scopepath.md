# Application paths through one use

15 December 2026 · Codex, TLCA-14-scope-path · [#273](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273) · base 66ac969 · initial proof outline

Take any order n ≥ 2. Read F for function and A for argument from the root to a hole, crossing no abstraction. Other subterms may be arbitrary. Ask when every such context C and term U admit pulling U out into a fresh binding, preserving membership in both directions. C014 gives all `F*` and `F*A`. The last A with a nonempty suffix splits every other path into an outer word and A F^k L, with L either A or F (choose the last nonfinal A).

Use one contractum with a first projection P of length s+1 ≥ n and G = λf.λy₁…yₖ.λx.f x I^s. Supply G P with k identities and pass the resulting identity to a receiver. Pull out P for L=A, G for L=F. Try to type the receiver at a polymorphic identity on the inside, then force a single domain in the expanded term. Test the receiver with an arbitrary payload from the hidden input construction. Pad outer A by I and consume each outer F with one unused receiver parameter. No lambda may intervene on the selected path.

The difficult obligation is AF. Recover the actual type Y of P at g P. Replace P with λx.P(v x) at Y, where v takes and returns the first domain of Y. To justify generalization on the path, show every free atom of that domain was already present in the assumption for g. A naive length argument overlooks short types ending in bound variables. Show they stay short on opening. Otherwise the tail at s+1 is protected by the level bound. In the AA case the projection itself is bound. Tests must include AA, AF at n=2, both boundary lengths, no prefix and both prefix directions.

Test necessity using a rejected payload, even if full transfer fails. A path’s failure is existential over siblings. It does not rule out moves with additional side conditions or settle #111. Require Lean verification, fresh replay and independent readings before promotion.

## Outcome and independent syntax check

[Proof 4490713](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/4490713ae64e9ea410d666d9e481234004419b5a) proves the full word classification and the stronger transfer for any prescribed interval starting at two. [Paper](../output/pdf/scopepath.pdf) · [Review](../reviews/scopepath.md) · [A040](../research/approaches/A040.md)

The missing step in the [draft](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/issues/273#issuecomment-7721762563) was the original length bound. A head can have a type with too few result arrows when it ends at an internal variable. That case stays short after outer openings. A padding idea wrapping the hole in fresh lambdas would change the path grammar. The final construction places the unused parameters inside the receiver sibling. No reduction of the outer binding is used in the reverse proof.

As a separate check on indexing, follow the actual constructors of the generated term without using the inductive path relation. From `formal/` after the [proof build](../docs/reproduction.md#application-paths) run

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 --stdin <<'LEAN'
import FrontierResearch.ScopePathClass
open FrontierResearch FrontierResearch.Term FrontierResearch.ScopePath

def words : Nat → List (List Dir)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [Dir.fn :: w, Dir.arg :: w]

-- Count surrounding binders when checking a sibling. A lambda on the
-- distinguished path fails even if the hole is visible below it.
def follows : Term → List Dir → Bool
  | .var 0, [] => true
  | .app f x, .fn :: w => slots x == 0 && follows f w
  | .app f x, .arg :: w => slots f == 0 && follows x w
  | _, _ => false

def checkWords : IO Unit := do
  let mut seen := []
  let t := Term.app dup dup
  for j in [:9] do
    for p in words j do
      for k in [:(9-j)] do
        for d in [Dir.fn,Dir.arg] do
          let w := word p k d
          let b := outside p 1 k d t
          unless follows b w && b.subst (single (moved 1 k d)) == inside p 1 k t do
            throw (IO.userError "wrong occurrence or substitution")
          seen := w :: seen
  let all := (List.range 11).flatMap words
  let bad := all.filter fun w => w.dropLast.contains Dir.arg
  unless seen.length == bad.length && bad.all seen.contains do
    throw (IO.userError "word coverage failed")
  IO.println s!"{seen.length} witnesses for {all.length} words, lengths zero through ten"
#eval checkWords
LEAN
```

Output was `2026 witnesses for 2047 words, lengths zero through ten`. Here s is 1 and the test is self-application of the duplicator to itself. The checker confirms the exact path with closed siblings and the substitution result. It tests no typing judgements. The unbounded results use [transfer](../formal/FrontierResearch/ScopePathClass.lean#L50) and [classification](../formal/FrontierResearch/ScopePathClass.lean#L70).

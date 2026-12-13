import FrontierResearch.ContactCertTree
import FrontierResearch.ContactFork

namespace FrontierResearch.Contact.Trial
open Msg Reply

def fork (ks : List Nat) : Position :=
  ([],sample :: post 1 (token 1) :: ks.map fun i => probe i 0 0)

/-- Both routes expose their own forbidden name. Removing either
probe leaves a winning reply. A single layer still proves nothing. -/
theorem forkTest :
    check (expand 2) 1 (fork [0,1]) = false ∧
    check (expand 2) 2 (fork [0,1]) = true ∧
    check (expand 2) 4 (fork [0]) = false ∧
    check (expand 2) 4 (fork [1]) = false := by
  decide

theorem immediate :
    check (expand 2) 0 ([],[post 0 star,post 0 (token 0)]) = false ∧
    check (expand 2) 1 ([],[post 0 star,post 0 (token 0)]) = true ∧
    check (expand 2) 1 ([],[post 0 (call [] 0 1)]) = true ∧
    check (expand 2) 1 ([],[probe 0 0 0,post 0 (token 0)]) = true ∧
    check (expand 2) 1 ([],[]) = false := by
  decide

/-- An endless unary chain has no finite loss tree and no hit. -/
def spin (_ : Unit) : Option (List Unit) := some [()]

theorem spinOpen (k : Nat) : check spin k () = false := by
  induction k <;> simp_all [check,spin]

theorem spinMiss (k : Nat) : ¬Hit spin k () := by
  intro h
  induction k with
  | zero => cases h
  | succ _ ih =>
    cases h with
    | stop e => contradiction
    | step _ _ w => exact ih w

end FrontierResearch.Contact.Trial

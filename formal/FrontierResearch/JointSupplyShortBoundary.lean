import FrontierResearch.JointSupplyShortList

namespace FrontierResearch.JointSupply.Short
open Term Ty Shell

def payload : Term := .app (.lam (.var 2)) (.var 0)
def rest (j : Nat) := retain (List.replicate j (.var 2)) payload

def remaining : Nat → Expr 3
  | 0 => .join (.later (.slot 1)) (.slot 0)
  | j+1 => .join (.later (remaining j)) (.slot 2)

theorem manyAsRun (j) : run (.var 0) (List.replicate j (.var 3)) = many j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : List.replicate (j+1) (Term.var 3) =
        List.replicate j (.var 3) ++ [.var 3] := by
      clear ih
      induction j with
      | zero => rfl
      | succ _ h => exact congrArg (List.cons _) h
    rw [e,← Shell.add,ih]
    rfl

theorem trialStep (l : j+2 ≤ n) : Step n (trial j j j) (rest j) := by
  let rs := List.replicate j (Term.var 2)
  have e : supply rs = .lam (many j) := by
    rw [supply,List.map_replicate]
    exact congrArg Term.lam (manyAsRun j)
  rw [trial,← e,rest]
  apply Step.under (rs := rs) .hole
  · rw [heldName,heldName,show rs.length = j from List.length_replicate]
    exact .app (.lam (.call (.var (i := 1) (k := 3) (by decide))))
      (.call (.var (i := 0) (k := 1) (by decide)))
  · simpa [rs] using l

theorem compiled (p j) : Compile p (plain 3) (rest j) (remaining j) := by
  induction j with
  | zero =>
    exact .join (.later (.slot (s := plain 3) (i := 1) rfl))
      (.slot (s := plain 3) (i := 0) rfl)
  | succ j ih =>
    exact .join (.later ih) (.slot (s := plain 3) (i := 2) rfl)

theorem canKeep (c : Clean (.scope 0) Γ) (v : Γ[0]? = some a) (z : Γ[1]? = some b)
    (y : Γ[2]? = some w) (j) : Deriv n Γ (rest j) b := by
  have q : Inputs n Γ (List.replicate j (.var 2)) (List.replicate j w) := by
    induction j with
    | zero => exact .nil
    | succ _ ih => exact .cons (.var y) ih
  exact q.keep c (.app (.lam (c _ (List.mem_of_getElem? v)) (.var z)) (.var v))

theorem residualPass {r : Nat → Nat} (j) (pos : 2 ≤ n)
    (l : ∀ i, i < 3 → n ≤ r i+1) : test n r [remaining j,probeGraph] := by
  rw [← direct (n := n) (.cons (compiled (n-2) j) (.cons (compileProbe _) .nil)) pos l]
  apply listOf (by omega) (exampleSeeds _)
  intro Γ c x
  have h := x 0 (by decide)
  have k := x 1 (by decide)
  have a := x 2 (by decide)
  simp only [exampleTypes,three] at h k a
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ⟨_,canKeep c h k a j⟩
  · exact ⟨_,.app (.var h) (.var a)⟩

/-- The short rule handles the family that defeated the forced domain
rule, including zero applications at two. -/
theorem repaired {r : Nat → Nat} (j) (l : ∀ i, i < 3 → j+2 ≤ r i+1) (ne : r 0 ≠ r 1) :
    Step (j+2) (trial j j j) (rest j) ∧
    test (j+2) r [remaining j,probeGraph] ∧
    Contact.Local.decideTerm (j+2) (original 3 r [trial j j j,probe]) = true ∧
    ¬ test (j+2) r [trialGraph j j j,probeGraph] := by
  have w := trialStep (n := j+2) (j := j) (by omega)
  have e := residualPass j (by omega) l
  exact ⟨w,e,(listAgreement (.cons (.cons w .nil) (.cons .nil .nil))
    (.cons (compiled _ j) (.cons (compileProbe _) .nil)) (by omega) l).mpr e,
    (pathSharp j l ne).2⟩

/-- One extra application makes this deletion a false positive. -/
theorem tooFar {r : Nat → Nat} (p) (l : ∀ i, i < 3 → p+2 ≤ r i+1) (ne : r 0 ≠ r 1) :
    test (p+2) r [remaining (p+1),probeGraph] ∧
    Contact.Local.decideTerm (p+2) (original 3 r [trial (p+1) (p+1) (p+1),probe]) = false := by
  exact ⟨residualPass _ (by omega) l,Bool.eq_false_iff.mpr
    (fun h => ne ((conflictExtra p l).mp h))⟩

end FrontierResearch.JointSupply.Short

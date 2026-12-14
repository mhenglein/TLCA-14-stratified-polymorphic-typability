import FrontierResearch.LastPathSites

namespace FrontierResearch.LastPath
open Term Ty Blot Prefix Hide Used Switch

def changed (j k : Nat) (x t : Term) :=
  Term.app (.lam (.app (fill 1 (call j x) (k+1)) (call j (payload t)))) (supplier j k)

theorem fed (k : Nat) (p : Deriv n Γ t (pad k a)) (d : Deriv n Γ (.var 1) polyId) :
    Deriv n Γ (fill 1 t k) a := by
  have aux : ∀ f k, fill 1 f (k+1) = fill 1 (.app f (.var 1)) k := by
    intro f k
    induction k with
    | zero => rfl
    | succ k ih => rw [fill,ih]; rfl
  induction k generalizing t with
  | zero => exact p
  | succ k ih => rw [aux]; exact ih (.app p d)

/-- The last argument now need only have type P → bottom.
The same free slot supplies it and each of the other k inputs. -/
theorem passes (pos : 2 ≤ n) (j k : Nat) (t : Term)
    (p : Deriv n [] x (.arr bottom (waitFor 1 answer))) :
    Typable n (changed j k x t) := by
  have b : Closed bottom := Nat.zero_lt_one
  have c : Clean (.scope 0) [bottom] := by simp [Clean,b]
  have cp : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have ce : Closed answer := ⟨b,b⟩
  let a := offer j k polyId bottom (waitFor 1 answer)
  have s : Deriv n [bottom] (supplier j k) a := weakenClosed (supply j k b (waitClosed 1 ce))
  have head : Deriv n [a,bottom] (trail (j+1) (.var 0))
      (.arr (.arr bottom (waitFor 1 answer))
        (pad k (.arr (.arr polyId bottom) (waitFor 1 answer)))) :=
    Used.consume j (.app (.var rfl) (weakenClosed (identityType n))) cp
  have y : Deriv n [a,bottom] (.var 1) bottom := .var rfl
  have before := fed k (.app head (weakenClosed p)) (fromLeaf y (by omega) cp)
  have final := Deriv.app before (fromLeaf y (by omega) ⟨cp,b⟩)
  have right := Deriv.app head (weakenClosed (cheapPort (by omega) t))
  have cg : Clean (.scope 0) [a,bottom] := List.forall_mem_cons.mpr ⟨s.closed c,c⟩
  have f := skipCall (r := 0) final pos ce (right.closed cg)
  exact ⟨_,_,c,.app (.lam (s.closed c) (.app f right)) s⟩

theorem filler (e : Thin 1 x y) (k : Nat) : Thin 1 (fill 1 x k) (fill 1 y k) := by
  induction k with
  | zero => exact e
  | succ _ ih => exact .app ih .var

theorem paid (pos : 2 ≤ n) (h : Thin 1 (Used.body j k t) s)
    (a : Source (j+1) 1 0 id s v) (p : Target (j+1) (k+1) 0 1 v s u)
    (e : Thin 0 (supplier j k) w) : Typable n (.app (.lam u) w) := by
  obtain ⟨_,rfl,g⟩ := write h p
  rcases read h a with x | x
  · have fresh : Clean (.fresh 0) [bottom] := by simp [Clean,bottom,Ty.ok,Guard.down,Guard.refOK]
    have i : Deriv n [.atom 0,bottom] ident answer := .lam Nat.zero_lt_one (.var rfl)
    have d : Deriv n [] dummy (.arr bottom (waitFor 1 answer)) :=
      .lam Nat.zero_lt_one (.gen fresh (.lam (a := .atom 0) True.intro i))
    exact thin (by omega) (passes pos j k t d) (.app (.lam (.app (filler x _) g)) e)
  · exact thin (by omega) (passes pos j k t (cheapPort (by omega) t))
      (.app (.lam (.app (filler x _) g)) e)

end FrontierResearch.LastPath

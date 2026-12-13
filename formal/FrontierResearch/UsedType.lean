import FrontierResearch.UsedRun

namespace FrontierResearch.Used
open Term Ty Hide Switch

theorem splitFree (pos : 1 ≤ n) (s : Scoped i t) (e : Γ[i]? = some bottom)
    (c : Clean (.scope 0) Γ) : ∃ a, Deriv n Γ (splitAtVar i t) a := by
  induction t generalizing i Γ with
  | var x =>
    have l := (List.getElem?_eq_some_iff.mp e).choose
    exact ⟨_,.var (List.getElem?_eq_getElem (Nat.lt_trans (show x < i from s) l))⟩
  | lam _ ih =>
    have b : Closed bottom := Nat.zero_lt_one
    obtain ⟨_,d⟩ := ih (i := i+1) (Γ := bottom :: Γ) s e (List.forall_mem_cons.mpr ⟨b,c⟩)
    exact ⟨_,.lam b d⟩
  | app _ _ l r =>
    obtain ⟨a,f⟩ := l s.1 e c
    obtain ⟨b,u⟩ := r s.2 e c
    have h : Closed (.arr a (.arr b bottom)) := ⟨f.closed c,u.closed c,Nat.zero_lt_one⟩
    exact ⟨_,.app (.app (fromLeaf (.var e) pos h) f) u⟩

/-- The marker can be arbitrary if it is given the universal leaf. -/
theorem cheapBody (pos : 1 ≤ n) (t : Term) (ca : Closed a) :
    Deriv n [a,bottom] (.lam (.app (.var 0) (splitAtVar 2 (closeSlots t)))) answer := by
  have b : Closed bottom := Nat.zero_lt_one
  have d : Clean (.scope 0) [bottom,a,bottom] := by simp [Clean,ca,b]
  obtain ⟨x,w⟩ := splitFree pos (sealedAt t 2) rfl d
  have h : Closed (.arr x bottom) := ⟨w.closed d,b⟩
  exact .lam b (.app (fromLeaf (.var rfl) pos h) w)

theorem cheapPort (pos : 1 ≤ n) (t : Term) :
    Deriv n [] (payload t) (.arr bottom (waitFor 1 answer)) := by
  have fresh : Clean (.fresh 0) [bottom] := by simp [Clean,bottom,Ty.ok,Guard.down,Guard.refOK]
  exact .lam Nat.zero_lt_one (.gen fresh
    (.lam (a := .atom 0) True.intro (cheapBody pos t True.intro)))

def feedTy (x : Ty) : Nat → Ty → Ty
  | 0, a => a
  | j+1, a => .arr (.arr x x) (feedTy x j a)

def offer (j k : Nat) (x y r : Ty) :=
  Ty.arr polyId (feedTy x j (.arr (.arr y r) (pad k (.arr (.arr x y) r))))

theorem gatherType (j k : Nat) (c : Clean (.scope 0) Γ)
    (u : Deriv n Γ z x) (cy : Closed y) (cr : Closed r) :
    Deriv n Γ (gather j k z) (feedTy x j (.arr (.arr y r) (pad k (.arr (.arr x y) r)))) := by
  have cx := u.closed c
  induction j generalizing Γ z with
  | zero =>
    have a : Closed (.arr y r) := ⟨cy,cr⟩
    have d : Clean (.scope 0) (.arr y r :: Γ) := List.forall_mem_cons.mpr ⟨a,c⟩
    have b : Deriv n (.arr y r :: Γ)
        (.lam (.app (.var 1) (.app (.var 0) z.shift.shift))) (.arr (.arr x y) r) :=
      .lam ⟨cx,cy⟩ (.app (.var rfl) (.app (.var rfl) ((u.shift c).shift d)))
    apply Deriv.lam a
    induction k with
    | zero => exact b
    | succ k ih => exact .lam ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩ (ih.shift d)
  | succ j ih =>
    have a : Closed (.arr x x) := ⟨cx,cx⟩
    exact .lam a (ih (List.forall_mem_cons.mpr ⟨a,c⟩) (.app (.var rfl) (u.shift c)))

theorem supply (j k : Nat) (cy : Closed y) (cr : Closed r) :
    Deriv n [] (supplier j k) (offer j k polyId y r) := by
  have b : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  exact .lam b (gatherType j k (by simp [Clean,b]) (.var rfl) cy cr)

theorem consume (j : Nat) (d : Deriv n Γ t (feedTy x j a)) (c : Closed x) :
    Deriv n Γ (trail j t) a := by
  induction j generalizing t with
  | zero => exact d
  | succ _ ih => exact ih (.app d (.lam c (.var rfl)))

end FrontierResearch.Used

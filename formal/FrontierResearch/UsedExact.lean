import FrontierResearch.UsedType

namespace FrontierResearch.Used
open Term Ty Hide Switch Blot

/-- Break just the first use, retaining all other bindings. -/
def broken (j k : Nat) := Term.lam (gather j k (.var 1))

theorem gatherRen (j k : Nat) (z : Term) (ρ : Nat → Nat) :
    (gather j k z).ren ρ = gather j k (z.ren ρ) := by
  have up (t : Term) (π : Nat → Nat) :
      t.shift.ren (liftIndex π) = (t.ren π).shift := by
    unfold shift; rw [renComp,renComp]; rfl
  have ig (t : Term) (π : Nat → Nat) : (ignore k t).ren π = ignore k (t.ren π) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ignore,Term.discard,ren,up,ih]; rfl
  induction j generalizing z ρ with
  | zero => rw [gather,ren,ig,ren,ren,ren,ren,ren,up,up]; rfl
  | succ j ih => rw [gather,ren,ih,ren,up]; rfl

theorem lost {v : Term} (h : Thin 0 (supplier j k) v.discard) : Thin 0 (broken j k) v.discard := by
  cases h with
  | lam p =>
    let π (i : Nat) := max i 1
    have f : π ∘ Nat.succ = id ∘ Nat.succ := by
      funext i
      exact Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le _))
    have r := p.up (k := 1) (ρ := π) (fun _ _ => Nat.le_max_right _ _)
    rw [gatherRen,shift,renComp,f,Function.id_comp] at r
    exact .lam r

theorem along (k : Nat) (d : Deriv n Γ f (pad k a)) : Deriv n Γ (trail k f) a := by
  induction k generalizing f with
  | zero => exact d
  | succ _ ih => exact ih (.app d (weakenClosed (identityType n)))

theorem share (pos : 2 ≤ n) (c : Clean (.scope 0) Γ) (cx : Closed x)
    (s : Deriv n Γ w (offer j k x x (waitFor 1 answer)))
    (v : Deriv n [] dummy (.arr x (waitFor 1 answer)))
    (u : Deriv n [] (payload t) (.arr x (waitFor 1 answer))) :
    Typable n (.app (.lam (body j k t)) w) := by
  let b := offer j k x x (waitFor 1 answer)
  have head : Deriv n (b :: Γ) (trail (j+1) (.var 0))
      (.arr (.arr x (waitFor 1 answer)) (pad k (.arr (.arr x x) (waitFor 1 answer)))) :=
    consume j (.app (.var rfl) (weakenClosed (identityType n))) cx
  have right := Deriv.app head (weakenClosed u)
  have last := Deriv.app (along k (.app head (weakenClosed v))) (.lam cx (.var (i := 0) rfl))
  have cb : Clean (.scope 0) (b :: Γ) := List.forall_mem_cons.mpr ⟨s.closed c,c⟩
  have a := skipCall (r := 0) last pos
    (show Closed answer from ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩) (right.closed cb)
  exact ⟨_,_,c,.app (.lam (s.closed c) (.app a right)) s⟩

theorem exactAt (pos : 2 ≤ n) (le : n ≤ k+1) (j : Nat) (t : Term) :
    Typable n (program j k t) ↔ Typable n t := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  have d := dummyType n
  exact ⟨recover (by omega) le,fun h =>
    share pos c (d.closed c).1 (supply _ _ (d.closed c).1 (d.closed c).2) d (payloadType pos h)⟩

theorem sever (pos : 2 ≤ n) (j k : Nat) (t : Term) :
    Typable n (.app (.lam (body j k t)) (broken j k)) := by
  have b : Closed bottom := Nat.zero_lt_one
  have p : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have r : Closed (waitFor 1 answer) := waitClosed 1 (show Closed answer from ⟨b,b⟩)
  have s : Deriv n [bottom] (broken j k) (offer j k bottom bottom (waitFor 1 answer)) :=
    .lam p (gatherType j k (by simp [Clean,p,b]) (.var rfl) b r)
  have fresh : Clean (.fresh 0) [bottom] := by simp [Clean,bottom,Ty.ok,Guard.down,Guard.refOK]
  have i : Deriv n [.atom 0,bottom] ident answer := .lam b (.var rfl)
  have d : Deriv n [] dummy (.arr bottom (waitFor 1 answer)) :=
    .lam b (.gen fresh (.lam (a := .atom 0) True.intro i))
  exact share pos (by simp [Clean,b]) b s d (cheapPort (by omega) t)

theorem strict (h : Beta (program j k t) p u) : Typable 1 u := by
  obtain ⟨_,f,x⟩ := operands j k t
  obtain ⟨_,rfl⟩ := (onlyBeta f x).2 h
  have c : Clean (.scope 0) [] := by simp [Clean]
  have b : Closed bottom := Nat.zero_lt_one
  have a : Closed answer := ⟨b,b⟩
  have cp : Closed polyId := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have call {y r : Ty} {v : Term} (d : Deriv 1 [] v (.arr y r)) :
      Deriv 1 [] (.app (trail (j+1) (supplier j k)) v) (pad k (.arr (.arr polyId y) r)) :=
    .app (consume j (.app (supply _ _ (d.closed c).1 (d.closed c).2) (identityType 1)) cp) d
  have p : Deriv 1 [] (payload t) (.arr bottom (.arr bottom answer)) :=
    .lam b (.lam b (cheapBody (Nat.le_refl _) t b))
  have right := call p
  have v : Deriv 1 [] dummy (.arr polyId
      (.arr (pad k (.arr (.arr polyId bottom) (.arr bottom answer))) answer)) :=
    .lam cp (.lam (right.closed c) (.lam b (.var rfl)))
  have left := Deriv.app (padElim k (call v)) (.lam cp (.var (i := 0) rfl))
  simp only [body,subst,trailSub,(payloadForm t).1.keepSub (σ := single (supplier j k)) (by simp)]
  exact ⟨[],_,c,.app left right⟩

theorem controls (j : Nat) :
    Typable 2 (program j 1 (.var 4)) ∧
    ¬ Typable 2 (program j 1 (.app dup dup)) ∧
    Typable 2 (.app (.lam (body j 1 (.app dup dup))) (broken j 1)) := by
  have v : Scoped 5 (.var 4) := Nat.lt_succ_self 4
  rw [exactAt (by decide) (by decide),exactAt (by decide) (by decide)]
  exact ⟨monotone (by decide) (normalOne (normalAt .var v)),noLoop 2,sever (by decide) _ _ _⟩

end FrontierResearch.Used

import FrontierResearch.JointSupplyShortRun

namespace FrontierResearch.JointSupply.Short
open Term Ty Shell Relay Only

/-- Each side term has one type in the same surrounding context. -/
inductive Inputs (n : Nat) (Γ : List Ty) : List Term → List Ty → Prop where
  | nil : Inputs n Γ [] []
  | cons : Deriv n Γ t a → Inputs n Γ ts ds → Inputs n Γ (t::ts) (a::ds)

theorem Inputs.length (h : Inputs n Γ rs ds) : ds.length = rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Inputs.closed (h : Inputs n Γ rs ds) (c : Clean (.scope 0) Γ) :
    Clean (.scope 0) ds := by
  induction h with
  | nil => simp [Clean]
  | cons d _ ih => exact List.forall_mem_cons.mpr ⟨d.closed c,ih⟩

theorem Inputs.keep (h : Inputs n Γ rs ds) (c : Clean (.scope 0) Γ)
    (v : Deriv n Γ t a) : Deriv n Γ (retain rs t) a := by
  induction h with
  | nil => exact v
  | cons d _ ih => exact .app (.lam (d.closed c) (ih.shift c)) d

theorem extract {rs : List Term} (d : Deriv n (b::Γ) (run f (rs.map Term.shift)) a) :
    ∃ ds, Inputs n Γ rs ds ∧ ∃ z, Deriv n (b::Γ) f z := by
  induction rs generalizing f with
  | nil => exact ⟨_,.nil,_,d⟩
  | cons r rs ih =>
    obtain ⟨_,p,_,h⟩ := ih (f := .app f r.shift) d
    obtain ⟨_,_,x,w⟩ := appParts h
    have u := Distribute.restrict (t := r) (ρ := Nat.succ) (Δ := Γ) w
      (fun _ _ e => e) (fun _ m => List.mem_cons_of_mem _ m)
    exact ⟨_,.cons u p,_,x⟩

theorem sides {rs : List Term} (d : Reduced n Γ (supply rs) a q) :
    ∃ ds, Inputs n Γ rs ds := by
  obtain ⟨_,_,_,_,k,_,_,_⟩ := d.decompose
  unfold supply at k
  cases k with
  | lam _ _ v =>
    obtain ⟨_,w,_⟩ := extract v.forget
    exact ⟨_,w⟩

theorem readRetained (rs : List Term) (d : Reduced n Γ (retain rs u) a q) :
    ∃ ds, Inputs n Γ rs ds ∧ Deriv n Γ u a := by
  induction rs generalizing a q with
  | nil => exact ⟨_,.nil,d.forget⟩
  | cons r rs ih =>
    obtain ⟨_,_,_,_,k,o,g,_⟩ := d.decompose
    rw [retain] at k
    cases k with
    | app f v =>
      obtain ⟨_,body⟩ := bodyAt f
      obtain ⟨_,p,w⟩ := ih (Overlap.remove body)
      exact ⟨_,.cons v.forget p,Redirect.finish g (Redirect.replay o w)⟩

/-- Keeping side terms before contraction prevents a false positive
even when the function is unused. This direction needs no order bound. -/
theorem forward {rs : List Term} (h : Uses rs.length 0 t u.shift) :
    Converts n (.app (.lam t) (supply rs)) (retain rs u) := by
  intro Γ a q d c
  obtain ⟨_,_,_,_,k,_,_,_⟩ := d.decompose
  cases k with
  | app _ v =>
    obtain ⟨_,p⟩ := sides v
    exact ⟨_,p.keep c d.forget,retainRun _ (erase h)⟩

end FrontierResearch.JointSupply.Short

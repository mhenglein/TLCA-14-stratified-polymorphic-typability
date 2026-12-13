import FrontierResearch.GrowControl

namespace FrontierResearch.Recall
open Term Ty Relay Grow

/-- Follow lambda bodies and the left children of applications.
The final variable must refer to exactly the starting slot i. -/
inductive Back : Nat → Term → Nat → Nat → Prop where
  | var : Back i (.var i) 0 0
  | lam : Back (i+1) t l a → Back i (.lam t) (l+1) a
  | app : Back i t l a → Back i (.app t u) l (a+1)

theorem account (h : Back i t l a) (d : Deriv n Γ t r) (e : Γ[i]? = some p) :
    p.rightLen+l ≤ r.rightLen+a := by
  induction d generalizing i l a with
  | var f => cases h; rw [e] at f; cases f; exact Nat.le_refl _
  | lam _ _ ih =>
    cases h with
    | lam b =>
      have g := ih b e
      rw [rightLen]; omega
  | app _ _ ih _ =>
    cases h with
    | app b =>
      have g := ih b e
      rw [rightLen] at g
      omega
  | gen _ _ ih => rw [rightLen,lenClose]; exact ih h e
  | @inst _ _ b u _ _ _ ih =>
    exact Nat.le_trans (ih h e) (Nat.add_le_add_right (lenOpen b (u := u) (d := 0)) a)

theorem afterRun (r : Run t u) (h : Back i u l a)
    (d : Deriv n Γ t b) (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) :
    p.rightLen+l ≤ b.rightLen+a := by
  obtain ⟨_,q⟩ := r
  induction q generalizing Γ b p with
  | nil => exact account h d e
  | cons s _ ih =>
    obtain ⟨_,w⟩ := normalize d c
    have f : (pruneEnv n Γ)[i]? = some (prune n some p) := by simp [pruneEnv,e]
    simpa only [pruneLength] using ih h (w.contract (pruneClean c) s) (pruneClean c) f

/-- Find the call and check the return at that exact depth.
The visited term as well as the selected call may be open. -/
inductive Visit (j l a : Nat) : Nat → Term → Term → Prop where
  | here : Head i s j t u → Run u v → Back i v l a → Visit j l a i s t
  | fn : Visit j l a i s t → Visit j l a i s (.app t v)
  | arg : Visit j l a i s t → Visit j l a i s (.app v t)
  | body : Visit j l a (i+1) s.shift t → Visit j l a i s (.lam t)

theorem balance (h : Visit j l a i s t) (w : Reduced n Γ t b q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p)
    (d : Deriv n Γ s p) (le : n+j ≤ p.rightLen) : j+1+l ≤ a := by
  induction h generalizing Γ b q with
  | here m r path =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    obtain ⟨f,g⟩ := applyHead m e core d le
    have h := afterRun r path f c e
    omega
  | fn _ ih =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    cases core with | app f _ => exact ih f c e d
  | arg _ ih =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    cases core with | app _ x => exact ih x c e d
  | body _ ih =>
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    cases core with
    | lam ca _ f => exact ih f (List.forall_mem_cons.mpr ⟨ca,c⟩) e (d.shift c)

def Alarm (n : Nat) (t s : Term) :=
  ∃ j l a, Bound n s t (n+j) ∧ Visit j l a 0 s.shift t ∧ a < j+1+l

theorem reject (h : Alarm n t s) : ¬ Typable n (.app (.lam t) s) := by
  rintro ⟨_,_,c,d⟩
  obtain ⟨_,_,_,b,v,no⟩ := h
  obtain ⟨_,w⟩ := normalize d c
  obtain ⟨_,_,_,_,core,_⟩ := w.decompose
  cases core with
  | app f x =>
    obtain ⟨_,_,_,_,m,o,g,_⟩ := f.decompose
    cases m with
    | lam ca _ body =>
      cases o
      cases g
      have cl := pruneClean (n := n) c
      exact Nat.not_lt_of_ge (balance v body (List.forall_mem_cons.mpr ⟨ca,cl⟩)
        rfl (x.forget.shift cl) (sound b body x.forget cl)) no

end FrontierResearch.Recall

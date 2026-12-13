import FrontierResearch.RedirectStep
import FrontierResearch.ColumnLimit

namespace FrontierResearch.Blot
open Term Ty

/-- At depth d a hole can be any free variable, even one already used
elsewhere. A retained bound variable keeps its exact index. -/
inductive Thin : Nat → Term → Term → Prop where
  | hole : d ≤ i → Thin d t (.var i)
  | var : Thin d (.var i) (.var i)
  | lam : Thin (d+1) s t → Thin d (.lam s) (.lam t)
  | app : Thin d f g → Thin d s t → Thin d (.app f s) (.app g t)

theorem Thin.refl (t : Term) : Thin d t t := by
  induction t generalizing d with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih jh => exact .app ih jh

theorem Thin.trans (h : Thin d s t) (p : Thin d t u) : Thin d s u := by
  induction p generalizing s with
  | var => exact h
  | hole l => exact .hole l
  | lam _ ih => cases h with | lam r => exact .lam (ih r)
  | app _ _ ih jh => cases h with | app f x => exact .app (ih f) (jh x)

theorem Thin.rename (h : Thin d s t) (f : ∀ i, i < d → ρ i = i)
    (g : ∀ i, d ≤ i → d ≤ ρ i) : Thin d s (t.ren ρ) := by
  induction h generalizing ρ with
  | @var d i =>
    by_cases z : i < d
    · rw [ren,f i z]; exact .var
    · exact .hole (g i (by omega))
  | hole l => exact .hole (g _ l)
  | app _ _ ih jh => exact .app (ih f g) (jh f g)
  | lam _ ih =>
    refine .lam (ih (ρ := liftIndex ρ) ?_ ?_)
    · intro i e
      cases i with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (f j (by omega))
    · intro i e
      cases i with
      | zero => omega
      | succ i => exact Nat.succ_le_succ (g i (by omega))

theorem Thin.up (h : Thin d s t) (o : ∀ i, d ≤ i → k ≤ ρ i) :
    Thin k (s.ren ρ) (t.ren ρ) := by
  induction h generalizing k ρ with
  | hole l => exact .hole (o _ l)
  | var => exact .var
  | app _ _ ih jh => exact .app (ih o) (jh o)
  | lam _ ih =>
    refine .lam (ih (ρ := liftIndex ρ) ?_)
    intro i e
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_le_succ (o i (by omega))

theorem Thin.sub (h : Thin d s t) (a : ∀ i, Thin k (σ i) (τ i))
    (z : ∀ i, d ≤ i → ∃ j, k ≤ j ∧ τ i = .var j) :
    Thin k (s.subst σ) (t.subst τ) := by
  induction h generalizing k σ τ with
  | hole l =>
    obtain ⟨_,le,e⟩ := z _ l
    rw [subst,e]; exact .hole le
  | var => exact a _
  | app _ _ ih jh => exact .app (ih a z) (jh a z)
  | lam _ ih =>
    refine .lam (ih (σ := liftTerms σ) (τ := liftTerms τ) ?_ ?_)
    · intro i
      cases i with
      | zero => exact .var
      | succ j => exact (a j).up (ρ := Nat.succ) (fun _ l => Nat.succ_le_succ l)
    · intro i l
      cases i with
      | zero => omega
      | succ j =>
        obtain ⟨b,le,e⟩ := z j (by omega)
        exact ⟨b+1,Nat.succ_le_succ le,by rw [liftTerms,e]; rfl⟩

theorem Thin.plug (h : Thin (d+1) s t) (v : Thin d a b) :
    Thin d (s.subst (single a)) (t.subst (single b)) := by
  refine h.sub ?_ ?_
  · intro i; cases i with
    | zero => exact v
    | succ => exact .var
  · intro i l
    cases i with
    | zero => omega
    | succ j => exact ⟨j,by omega,rfl⟩

/-- A step surviving erasure lifts at exactly the same address. -/
theorem liftBeta (h : Thin d s t) (p : Beta t a u) :
    ∃ v, Beta s a v ∧ Thin d v u := by
  induction p generalizing s d with
  | root =>
    cases h with
    | app f x => cases f with | lam b => exact ⟨_,.root,b.plug x⟩
  | body _ ih =>
    cases h with
    | lam b => obtain ⟨_,r,q⟩ := ih b; exact ⟨_,.body r,.lam q⟩
  | fn _ ih =>
    cases h with
    | app f x => obtain ⟨_,r,q⟩ := ih f; exact ⟨_,.fn r,.app q x⟩
  | arg _ ih =>
    cases h with
    | app f x => obtain ⟨_,r,q⟩ := ih x; exact ⟨_,.arg r,.app f q⟩

theorem thinDeriv (pos : 1 ≤ n) (p : Deriv n Γ s a) (h : Thin d s t)
    (c : Clean (.scope 0) Γ) (g : ∀ i, d ≤ i → i < Γ.length → Γ[i]? = some bottom)
    (l : slots t ≤ Γ.length) : Deriv n Γ t a := by
  induction p generalizing t d with
  | gen f _ ih => exact .gen f (ih h c g l)
  | inst _ le cl ih => exact .inst (ih h c g l) le cl
  | var e =>
    cases h with
    | var => exact .var e
    | hole le =>
      exact fromLeaf (.var (g _ le l)) pos (c _ (List.mem_of_getElem? e))
  | app f b ih jh =>
    cases h with
    | hole le => exact fromLeaf (.var (g _ le l)) pos ((f.closed c).2)
    | app x y =>
      exact .app (ih x c g (Nat.le_trans (Nat.le_max_left _ _) l))
        (jh y c g (Nat.le_trans (Nat.le_max_right _ _) l))
  | @lam a Γ _ _ ca b ih =>
    have c' : Clean (.scope 0) (a :: Γ) := List.forall_mem_cons.mpr ⟨ca,c⟩
    cases h with
    | hole le => exact fromLeaf (.var (g _ le l)) pos ⟨ca,b.closed c'⟩
    | lam q =>
      rw [slots] at l
      refine .lam ca (ih q c' ?_ (by simp; omega))
      intro i e w
      cases i with
      | zero => omega
      | succ i => exact g i (by omega) (Nat.lt_of_succ_lt_succ w)

theorem thin (pos : 1 ≤ n) (p : Typable n s) (h : Thin 0 s t) : Typable n t := by
  obtain ⟨Γ,_,c,a⟩ := p
  let k := max Γ.length (slots t)
  have b := a.free c pos (k := k) (Nat.le_max_left _ _)
  refine ⟨_,_,leavesClean k,thinDeriv pos b h (leavesClean k) ?_ ?_⟩
  · intro i _ l
    exact List.getElem?_replicate_of_lt (by simpa [leavesEnv] using l)
  · simp [leavesEnv,k]; omega

end FrontierResearch.Blot

import FrontierResearch.Capacity

namespace FrontierResearch
open Ty

/-- The syntax rule just below the final quantifier block. -/
inductive Core (n : Nat) : List Ty → Term → Ty → Prop where
  | var : Γ[i]? = some a → Core n Γ (.var i) a
  | lam : Closed a → Trim n a → Reduced n (a :: Γ) t b q →
      Core n Γ (.lam t) (.arr a b)
  | app : Reduced n Γ f (.arr a b) p → Reduced n Γ t a q → Core n Γ (.app f t) b

theorem Core.reduced (p : Core n Γ t a) : Reduced n Γ t a false := by
  cases p with
  | var e => exact .var e
  | app f u => exact .app f u
  | lam c m b => exact .lam c m b

inductive Opens (n : Nat) : Ty → Ty → Nat → Prop where
  | nil : Opens n a a 0
  | step : b.level 0 ≤ n → Closed u → Trim n u →
      Opens n (openAt u 0 b) a k → Opens n (.all b) a (k+1)

inductive Closes (n : Nat) (Γ : List Ty) (a : Ty) : Ty → Nat → Prop where
  | nil : Closes n Γ a a 0
  | step : Clean (.fresh x) Γ → live n (b.close x 0) →
      Closes n Γ a b k → Closes n Γ a (.all (b.close x 0)) (k+1)

theorem Opens.last (p : Opens n a (.all b) k) (h : b.level 0 ≤ n) (c : Closed u)
    (m : Trim n u) : Opens n a (openAt u 0 b) (k+1) := by
  generalize eq : Ty.all b = t at p
  induction p with
  | nil => cases eq; exact .step h c m .nil
  | step cost cl tr _ i => exact .step cost cl tr (i eq)

theorem Opens.keep (p : Opens n a b k) (c : Closed a) (m : Trim n a) :
    Closed b ∧ Trim n b := by
  induction p with
  | nil => exact ⟨c,m⟩
  | step _ cl tr _ i => exact i (scopeOpen c cl) (m.2.openAt cl tr)

/-- Any further specializations after opening the identity-on-types binder
can be folded into its single arbitrary replacement. -/
theorem Opens.compress (p : Opens n a b k) (c : Closed a) (m : Trim n a) :
    ∃ j, Opens n a b j ∧ j ≤ a.leading := by
  induction p with
  | nil => exact ⟨_,.nil,Nat.zero_le _⟩
  | @step u t b k cost cl tr p i =>
    have d : Closed (openAt u 0 t) := scopeOpen c cl
    have r := m.2.openAt (d := 0) cl tr
    by_cases e : t = .ref 0
    · obtain ⟨bc,bm⟩ := p.keep d r
      subst t
      refine ⟨1, .step (u := b) cost bc bm ?_, Nat.le_refl _⟩
      simpa [openAt] using (Opens.nil (n := n) (a := b))
    · obtain ⟨j,q,le⟩ := i d r
      rw [leadingOpen m.2 e] at le
      exact ⟨_,.step cost cl tr q,Nat.succ_le_succ le⟩

theorem Closes.keep (p : Closes n Γ a b k) (c : Closed a) (m : Trim n a) :
    Closed b ∧ Trim n b ∧ k ≤ b.leading := by
  induction p with
  | nil => exact ⟨c,m,Nat.zero_le _⟩
  | step _ h _ i =>
    obtain ⟨d,l,q⟩ := i
    refine ⟨scopeClose d,⟨of_decide_eq_true h, l.close⟩, ?_⟩
    rw [leading,leadingClose]
    exact Nat.succ_le_succ q

theorem Reduced.decompose (p : Reduced n Γ t b q) :
    ∃ a r j k, Core n Γ t a ∧ Opens n a r j ∧ Closes n Γ r b k ∧ (q = false → r = b) := by
  induction p with
  | var e => exact ⟨_,_,_,_,.var e,.nil,.nil,fun _ => rfl⟩
  | lam c m p _ => exact ⟨_,_,_,_,.lam c m p,.nil,.nil,fun _ => rfl⟩
  | app f u _ _ => exact ⟨_,_,_,_,.app f u,.nil,.nil,fun _ => rfl⟩
  | gen f h _ i =>
    obtain ⟨a,r,j,k,v,d,e,_⟩ := i
    exact ⟨a,r,j,_,v,d,.step f h e,by simp⟩
  | inst _ h c m i =>
    obtain ⟨a,r,j,k,v,d,_,e⟩ := i
    rw [e rfl] at d
    exact ⟨a,_,_,0,v,d.last h c m,.nil,fun _ => rfl⟩

theorem boundedBlock (p : Reduced n Γ t b q) (c : Clean (.scope 0) Γ) (m : TrimEnv n Γ) :
    ∃ a r j k, Core n Γ t a ∧ Opens n a r j ∧ Closes n Γ r b k ∧ j ≤ blockLimit n ∧ k ≤ blockLimit n := by
  obtain ⟨a,r,i,k,h,d,e,_⟩ := p.decompose
  have ca := h.reduced.forget.closed c
  have ma := h.reduced.trim m
  obtain ⟨j,s,l⟩ := d.compress ca ma
  obtain ⟨cr,mr⟩ := d.keep ca ma
  obtain ⟨_,mt,w⟩ := e.keep cr mr
  exact ⟨a,r,j,k,h,s,e,Nat.le_trans l (leadingBound ma),Nat.le_trans w (leadingBound mt)⟩

end FrontierResearch

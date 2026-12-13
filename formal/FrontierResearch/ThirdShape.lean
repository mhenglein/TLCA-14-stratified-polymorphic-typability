import FrontierResearch.ThirdLeft

namespace FrontierResearch.Third
open Ty Term Uniform Relay

inductive Shallow : Ty → Prop where
  | point (x) : Shallow (.atom x)
  | edge (x y) : Shallow (.arr (.atom x) (.atom y))

theorem plainLeft (h : Trim n a) (z : left a = 0) (t : tip x a) : a = .atom x := by
  induction a with
  | atom => exact congrArg Ty.atom (Eq.symm t)
  | ref => contradiction
  | arr => simp [left] at z
  | all _ ih =>
    have e := ih h.2 z t
    have p := h.1.1
    rw [e,level] at p
    omega

theorem plainRight (h : Trim n a) (z : rightLen a = 0) (t : ends x a) : a = .atom x := by
  induction a with
  | atom => exact congrArg Ty.atom (Eq.symm t)
  | ref => contradiction
  | arr => simp [rightLen] at z
  | all _ ih =>
    have e := ih h.2 z t
    have p := h.1.1
    rw [e,level] at p
    omega

theorem shallow (h : Trim n a) (l : left a < 2) (r : rightLen a < 2)
    (t : tip x a) (u : ends y a) : Shallow a := by
  induction a with
  | atom => exact .point _
  | ref => contradiction
  | all _ ih =>
    have e := ih h.2 l r t u
    have p := h.1.1
    cases e <;> simp [level,forkCost] at p
  | arr a b =>
    rw [left] at l
    rw [rightLen] at r
    have s := plainLeft (a := a) (x := x) h.1 (by omega) t
    have z := plainRight (a := b) (x := y) h.2 (by omega) u
    rw [s,z]
    exact .edge _ _

/-- The frontier at order three has just one domain arrow available.
A longer or internally bound terminal path prevents the self-call. -/
theorem shape (i : Reduced 3 Γ ident a q) (v : Reduced 3 Γ t a w)
    (c : Clean (.scope 0) Γ) (l : ¬ Stuck 3 a) (r : ¬ Frame 2 a) :
    ∃ b d p, Shallow b ∧ Reduced 3 Γ t (.arr b d) p ∧
      ∃ z, Reduced 3 (b :: Γ) (.var 0) d z := by
  generalize e : ident = u at i
  induction i generalizing w with
  | var | app => cases e
  | @lam b _ _ d _ cb tb f =>
    cases e
    have g := (Feed.bound (Feed.start (i := 0)) f.forget (a := b) rfl).1
    have h : ¬ (2 ≤ b.rightLen ∨ internal 0 b) := fun y => r ⟨y,g⟩
    have k : ¬ (2 ≤ left b ∨ inside 0 b) := by
      rintro (j|j)
      · exact l (.inl (Nat.succ_le_succ j))
      · exact l (.inr j)
    rcases terminal cb with m | ⟨y,m⟩
    · exact (h (.inr m)).elim
    rcases tipOr cb with s | ⟨x,s⟩
    · exact (k (.inr s)).elim
    exact ⟨b,d,_,shallow tb (Nat.lt_of_not_ge (fun z => k (.inl z)))
      (Nat.lt_of_not_ge (fun z => h (.inl z))) s m,v,_,f⟩
  | gen _ cost d ih =>
    obtain ⟨_,v'⟩ := reopen v c (d.forget.closed c) (of_decide_eq_true cost).2
    exact ih v' c (fun h => l (closeStuck h)) (fun h => r (Frame.close h).1) e
  | inst h =>
    cases e
    exact (noOpenLambda h).elim

theorem shared (d : Joint 3 dup ident t) :
    ∃ Γ b e p, Shallow b ∧ Reduced 3 Γ t (.arr b e) p ∧
      ∃ z, Reduced 3 (b :: Γ) (.var 0) e z := by
  obtain ⟨Γ,a,_,c,f,i,v⟩ := d
  obtain ⟨_,g⟩ := normalize f c
  obtain ⟨_,l⟩ := normalize i c
  obtain ⟨_,r⟩ := normalize v c
  obtain ⟨_,body⟩ := bodyAt g
  exact ⟨_,shape l r (pruneClean c) (freeLeft body)
    (fun h => h.noSelf rfl body.forget)⟩

end FrontierResearch.Third

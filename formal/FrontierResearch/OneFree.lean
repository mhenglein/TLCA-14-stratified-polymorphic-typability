import FrontierResearch.Composition
import FrontierResearch.Decide

namespace FrontierResearch
open Term Ty

/-- The renaming can identify variables. To reverse it, compare the
assumptions at used slots and preserve every freshness side condition. -/
theorem Deriv.pull (h : Deriv n Γ (t.ren ρ) a)
    (look : ∀ i, i < slots t → Δ[i]? = Γ[ρ i]?)
    (fresh : ∀ x, Clean (.fresh x) Γ → Clean (.fresh x) Δ) :
    Deriv n Δ t a := by
  generalize eq : t.ren ρ = u at h
  induction h generalizing t ρ Δ with
  | var e =>
    cases t <;> simp only [ren] at eq <;> cases eq
    exact .var ((look _ (Nat.lt_succ_self _)).trans e)
  | @lam b Γ s c cl _ h =>
    cases t <;> simp only [ren] at eq <;> cases eq
    apply Deriv.lam cl
    apply h (ρ := liftIndex ρ) _ _ rfl
    · intro i le
      cases i with
      | zero => rfl
      | succ i => exact look _ (by rw [slots]; omega)
    · intro x f
      have z : Clean (.fresh x) Γ := fun _ e => f _ (List.mem_cons_of_mem _ e)
      simpa [Clean] using And.intro (f b List.mem_cons_self) (fresh x z)
  | app _ _ l r =>
    cases t <;> simp only [ren] at eq <;> cases eq
    simp only [slots] at look
    exact .app (l (fun i le => look i (by omega)) fresh rfl)
      (r (fun i le => look i (by omega)) fresh rfl)
  | gen e _ h => exact .gen (fresh _ e) (h look fresh eq)
  | inst _ p cl h => exact .inst (h look fresh eq) p cl

def mergeFree (t : Term) := t.ren (fun _ => 0)

theorem mergedSlots (t : Term) : slots (mergeFree t) ≤ 1 := by
  suffices ∀ (u : Term) (ρ : Nat → Nat) (k : Nat), (∀ i, ρ i < k) → slots (u.ren ρ) ≤ k from
    this t _ _ (fun _ => Nat.zero_lt_one)
  intro u
  induction u with
  | var i => exact fun _ _ h => h i
  | app _ _ l r => exact fun _ _ h => Nat.max_le.mpr ⟨l _ _ h,r _ _ h⟩
  | lam u l =>
    intro ρ k h
    have e : slots (u.ren (liftIndex ρ)) ≤ k+1 := by
      apply l
      intro i
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (h i)
    rw [ren,slots]
    omega

theorem oneSlot (pos : 1 ≤ n) :
    Typable n t ↔ ∃ a, Deriv n [bottom] (mergeFree t) a := by
  constructor
  · rintro ⟨Γ,a,c,d⟩
    exact ⟨a,d.move c (fun _ _ _ => .inr ⟨pos,rfl⟩)⟩
  · rintro ⟨a,d⟩
    refine ⟨leavesEnv (slots t),a,leavesClean _,d.pull ?_ ?_⟩
    · intro i lt
      simp [leavesEnv,lt]
    · intro x h b m
      obtain rfl : b = bottom := (List.mem_replicate.mp m).2
      trivial

theorem mergeFreeIff (pos : 1 ≤ n) : Typable n (mergeFree t) ↔ Typable n t := by
  rw [oneSlot (t := t) pos]
  constructor
  · rintro ⟨Γ,a,c,d⟩
    have p := cutEnv d (mergedSlots t)
    have l : (Γ.take 1).length ≤ 1 := by rw [List.length_take]; omega
    have e : Clean (.scope 0) (Γ.take 1) := fun a h => c a (List.mem_of_mem_take h)
    exact ⟨_,p.free e pos l⟩
  · rintro ⟨a,d⟩
    exact ⟨_,_,leavesClean 1,d⟩

theorem mergeRen (t : Term) (ρ : Nat → Nat) : mergeFree (t.ren ρ) = mergeFree t := by
  suffices ∀ (u : Term) (g f : Nat → Nat), (∀ i, g (f i) = g i) →
      (u.ren f).ren g = u.ren g from this t _ ρ (fun _ => rfl)
  intro u
  induction u with
  | var i => exact fun g f h => congrArg Term.var (h i)
  | app _ _ l r => intro g f h; rw [ren,ren,ren,l g f h,r g f h]
  | lam t p =>
    intro g f h
    rw [ren,ren,ren,p]
    intro i
    cases i <;> simp [liftIndex,h]

/-- No injectivity or freshness condition on free names is required. -/
theorem freeNames (pos : 1 ≤ n) (ρ : Nat → Nat) :
    Typable n (t.ren ρ) ↔ Typable n t := by
  rw [← mergeFreeIff (t := t.ren ρ) pos, mergeRen, mergeFreeIff pos]

def Check.compact (n : Nat) (t : Term) :=
  Check.decideOrder n (if n = 0 then t else mergeFree t)

theorem Check.compactIff (n : Nat) (t : Term) : Check.compact n t = true ↔ Typable n t := by
  rw [compact,decideOrderIff]
  split
  · exact Iff.rfl
  · exact mergeFreeIff (by omega)

theorem mergeControl :
    mergeFree (.lam (.app (.var 502) (.var 0))) = .lam (.app (.var 1) (.var 0)) := rfl

theorem keepZero :
    Typable 0 (.app (.var 0) (.var 1)) ∧
    ¬ Typable 0 (mergeFree (.app (.var 0) (.var 1))) := by
  constructor
  · exact ⟨[.arr (.atom 0) (.atom 0),.atom 0],.atom 0, by simp [Clean,ok,Guard.atomOK],
      .app (a := .atom 0) (.var rfl) (.var rfl)⟩
  · rintro ⟨Γ,a,c,d⟩
    have q := cutEnv d (mergedSlots _)
    have l : 1 ≤ Γ.length := enough d
    cases Γ with
    | nil => contradiction
    | cons b Γ =>
      have e : Closed b := c b List.mem_cons_self
      exact noSimpleDup ⟨[],_,by simp [Clean],.lam e q⟩

end FrontierResearch

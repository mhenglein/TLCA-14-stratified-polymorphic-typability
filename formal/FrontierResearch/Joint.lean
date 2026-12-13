import FrontierResearch.Uniform

namespace FrontierResearch.Uniform
open Term Ty Switch

/-- Internal proof device. The two sources must supply one input type
for the same receiver, in a common environment. -/
def Joint (n : Nat) (h u v : Term) :=
  ∃ Γ a b, Clean (.scope 0) Γ ∧ Deriv n Γ h (.arr a b) ∧ Deriv n Γ u a ∧ Deriv n Γ v a

theorem Joint.swap (d : Joint n h u v) : Joint n h v u := by
  obtain ⟨Γ,a,b,c,f,l,r⟩ := d
  exact ⟨Γ,a,b,c,f,r,l⟩

/-- Normalize all three judgments at once, even the ones that do not step. -/
theorem Joint.step (d : Joint n h u v) (s : Beta u p t) : Joint n h t v := by
  obtain ⟨Γ,a,b,c,f,l,r⟩ := d
  obtain ⟨_,g⟩ := normalize f c
  obtain ⟨_,y⟩ := normalize l c
  obtain ⟨_,z⟩ := normalize r c
  exact ⟨_,_,_,pruneClean c,g.forget,y.contract (pruneClean c) s,z.forget⟩

theorem Joint.both (d : Joint n h u v) (s : Beta u p t) (w : Beta v q y) :
    Joint n h t y := ((d.step s).swap.step w).swap

theorem shiftBack (pos : 1 ≤ n) (d : Deriv n Γ u.shift a) (c : Clean (.scope 0) Γ) :
    Deriv n (leavesEnv Γ.length) u a := by
  have r := d.move (Δ := leavesEnv Γ.length) (ρ := Nat.pred) c (by
    intro i w e
    exact .inr ⟨pos,by
      have h := (List.getElem?_eq_some_iff.mp e).choose
      exact List.getElem?_replicate_of_lt (Nat.lt_of_le_of_lt (Nat.pred_le i) h)⟩)
  rwa [shift,renBack u (fun _ => rfl)] at r

theorem Joint.unshift (d : Joint n h.shift u.shift v.shift) (pos : 1 ≤ n) :
    Joint n h u v := by
  obtain ⟨Γ,a,b,c,f,l,r⟩ := d
  exact ⟨_,_,_,leavesClean _,shiftBack pos f c,shiftBack pos l c,shiftBack pos r c⟩

theorem Joint.feed (d : Joint n h (trail k ((delay i k).subst σ))
    (trail k ((delay i k).subst τ))) : Joint n h (σ i) (τ i) := by
  induction k generalizing i σ τ with
  | zero => exact d
  | succ k ih =>
    have step (ρ : Nat → Term) :
        ∃ p, Beta (trail (k+1) ((delay i (k+1)).subst ρ)) p (trail k ((delay i k).subst ρ)) := by
      have e : (delay i (k+1)).subst ρ = ((delay i k).subst ρ).discard := by
        rw [delay,subst,← delayMap i (i+1) k Nat.succ rfl]
        rw [renSub _ (τ := ρ) (π := Nat.succ) (fun _ => rfl)]
      rw [e,trail]
      have b := Beta.root (b := ((delay i k).subst ρ).shift) (u := ident)
      rw [eraseArgument] at b
      exact trailStep k b
    obtain ⟨_,s⟩ := step σ
    obtain ⟨_,r⟩ := step τ
    exact ih (d.both s r)

/-- Retain the actual argument type of h when replacing the active use
by the passive one. Only then substitute the producer. -/
theorem common (pos : 1 ≤ n) (le : n ≤ k+1) (d : Typable n (pair k h u v)) :
    Joint n h u v := by
  obtain ⟨Γ,_,c,z⟩ := d
  obtain ⟨_,r⟩ := normalize z c
  obtain ⟨_,_,_,_,s,_,_,_⟩ := r.decompose
  cases s with
  | app fn arg =>
    obtain ⟨_,_,_,_,a,o,g,_⟩ := fn.decompose
    cases a with
    | lam cl _ body =>
      cases o
      cases g
      have lock := (firstLocked arg.forget (pruneClean c) le).2
      have cc := List.forall_mem_cons.mpr ⟨cl,pruneClean (n := n) c⟩
      obtain ⟨_,_,pas,act⟩ := appParts body.forget
      obtain ⟨_,_,_,call⟩ := appParts pas
      obtain ⟨_,_,f,right⟩ := appParts act
      have j := Route.replace (v := u.shift.shift) .atCall call cc rfl lock
      have l := Route.replace (trailRoute k (v := u.shift.shift) .atCall) right cc rfl lock
      have leftSide := (l.2 j.1).plug arg.forget (pruneClean c)
      have rightSide := right.plug arg.forget (pruneClean c)
      have receiver := f.plug arg.forget (pruneClean c)
      rw [eraseArgument] at receiver
      rw [trailSub,subst,eraseArgument] at leftSide rightSide
      have both : Joint n h.shift (trail k (.app (first k) u.shift))
          (trail k (.app (first k) v.shift)) :=
        ⟨_,_,_,pruneClean c,receiver,leftSide,rightSide⟩
      obtain ⟨_,p⟩ := trailStep k (Beta.root (b := delay 0 k) (u := u.shift))
      obtain ⟨_,q⟩ := trailStep k (Beta.root (b := delay 0 k) (u := v.shift))
      exact (Joint.feed (i := 0) (both.both p q)).unshift pos

theorem Joint.build (d : Joint n h u v) (k : Nat) (pos : 2 ≤ n) :
    Typable n (test k h u v) := by
  obtain ⟨Γ,a,b,c,f,l,r⟩ := d
  have g : Clean (.scope 0) (bottom :: Γ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact Nat.zero_lt_one
    · exact c z m
  exact Switch.build pos c f l r (monoFirst k g (l.closed c)) (.var rfl) (.var rfl)

theorem criterion (pos : 2 ≤ n) (le : n ≤ k+1) :
    Typable n (test k h u v) ↔ Joint n h u v :=
  ⟨fun d => common (by omega) le ((withoutWrapper (by omega)).mp d),fun d => d.build k pos⟩

/-- For arbitrary open inputs the arity ceases to matter at n. -/
theorem lengthIndependent (pos : 2 ≤ n) (l : n ≤ k+1) (r : n ≤ j+1) :
    Typable n (test k h u v) ↔ Typable n (test j h u v) :=
  (criterion pos l).trans (criterion pos r).symm

/-- Fix n. A test that works with any one arity at least n works at
every positive arity, including those below n. -/
theorem allLengths (pos : 2 ≤ n) (l : n ≤ k+1) :
    Typable n (test k h u v) ↔ ∀ j, Typable n (test j h u v) :=
  ⟨fun d j => ((criterion pos l).mp d).build j pos,fun d => d k⟩

def constant (k : Nat) := Term.lam (first k)

theorem constantDiscard (k : Nat) : constant k = (first k).discard := by
  unfold constant Term.discard shift
  rw [firstRen]

theorem constantDup (k n : Nat) : Typable n (.app dup (constant k)) ↔ 2 ≤ n := by
  rw [constantDiscard,dupDiscard]
  exact and_iff_left ⟨[],_,by simp [Clean],projectionType k n⟩

/-- The independent choices in the two slots after D duplicates its
input all work at order zero, even the two mixed choices. -/
theorem allFour (k : Nat) :
    ∀ u v, (u = ident ∨ u = constant k) → (v = ident ∨ v = constant k) →
      Typable 0 (.app u v) := by
  intro u v hu hv
  have val : ∃ a, Deriv 0 [] v a := by
    rcases hv with rfl | rfl
    · exact ⟨_,.lam (a := .atom 0) True.intro (.var rfl)⟩
    · rw [constantDiscard]
      exact ⟨_,(projectionType k 0).discard (by simp [Clean])⟩
  obtain ⟨a,d⟩ := val
  have c := d.closed (by simp [Clean])
  rcases hu with rfl | rfl
  · exact ⟨[],a,by simp [Clean],.app (.lam c (.var rfl)) d⟩
  · rw [constantDiscard]
    exact ⟨[],_,by simp [Clean],.app (.lam c ((projectionType k 0).shift (by simp [Clean]))) d⟩

theorem identityDup (n : Nat) : Typable n (.app dup ident) ↔ 2 ≤ n :=
  projectionOrder 0 n

theorem impossible (le : n ≤ k+1) (d : Joint n dup ident (constant k)) : False := by
  obtain ⟨_,_,_,c,f,i,v⟩ := d
  obtain ⟨_,g⟩ := normalize f c
  obtain ⟨_,l⟩ := normalize i c
  obtain ⟨_,r⟩ := normalize v c
  exact incompatible g l r (pruneClean c) le

/-- Yet the original test has unbounded least order. -/
theorem jointCost (k n : Nat) :
    Typable n (test k dup ident (constant k)) ↔ k+2 ≤ n := by
  constructor
  · intro d
    by_cases bad : k+2 ≤ n
    · exact bad
    exfalso
    have le : max 1 n ≤ k+1 := by omega
    have pos : 1 ≤ max 1 n := Nat.le_max_left _ _
    exact impossible le (common pos le
      ((withoutWrapper pos).mp (monotone (Nat.le_max_right 1 n) d)))
  · intro hi
    exact (independent hi).mpr ⟨⟨[],_,by simp [Clean],
      .lam (a := .atom 0) True.intro (.var rfl)⟩,(constantDup k n).mpr (by omega)⟩

end FrontierResearch.Uniform

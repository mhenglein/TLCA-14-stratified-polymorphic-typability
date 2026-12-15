import FrontierResearch.ScopePathTail
import FrontierResearch.CrossingBoundary

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

/-- The function placed at the end of an AF path. -/
def maker (s k : Nat) := Term.lam (hold k (loopBody s))

def Wide (r : Nat) (a : Ty) := r ≤ a.rightLen ∨ internal 0 a

def Outer (P : Ty → Prop) : Ty → Prop
  | .all a => Outer P a
  | .arr a _ => P a
  | _ => False

theorem unhold (p : Reduced n Γ (hold k t) b q) : ∃ a u, Reduced n Γ t a u := by
  induction k generalizing b q with
  | zero => exact ⟨_,_,p⟩
  | succ k ih =>
    rw [hold] at p
    obtain ⟨_,_,_,_,core,_⟩ := p.decompose
    cases core with
    | lam _ _ d => exact ih (Overlap.remove d)

theorem applied (h : Feed i j t) (k : Nat) : Feed i (j+k) (trail k t) := by
  induction k generalizing j t with
  | zero => exact h
  | succ k ih =>
    rw [trail]
    simpa only [Nat.add_right_comm j 1 k,Nat.add_assoc] using ih h.push

theorem wideClose (a : Ty) (h : Outer (Wide r) a) :
    Outer (Wide r) (a.close x d) := by
  induction a generalizing d with
  | atom | ref => contradiction
  | all _ ih => exact ih h
  | arr a _ =>
    change Wide r (a.close x d)
    unfold Wide
    rw [lenClose]
    exact Or.imp_right internal.close h

/-- A short result branch has to end in its own bound variable. -/
theorem wideMaker (p : Reduced n Γ (maker s k) b q) : Outer (Wide (s+1)) b := by
  obtain ⟨_,_,_,_,core,o,g,-⟩ := p.decompose
  cases core with
  | @lam a _ _ _ _ ca _ d =>
    cases o
    clear p
    induction g with
    | step _ _ _ ih => exact wideClose _ ih
    | nil =>
      obtain ⟨_,_,v⟩ := unhold d
      obtain ⟨_,_,_,_,u,_⟩ := v.decompose
      cases u with
      | lam _ _ z =>
        rcases terminal ca with e | ⟨x,e⟩
        · exact Or.inr e
        have h := (applied (i := 1) (Feed.push Feed.start) s).bound z.forget (a := a) rfl
        have := (h.2 x e).2
        exact Or.inl (by omega)

def Protected (x r : Nat) (a : Ty) :=
  Wide r a ∧ (r ≤ a.rightLen → tailDepth x r a = 0)

theorem protect (a : Ty) (w : Outer (Wide r) a) (f : a.ok (.fresh x)) :
    Outer (Protected x r) a := by
  induction a with
  | atom | ref => contradiction
  | all _ ih => exact ih w f
  | arr => exact ⟨w,fun _ => noTail _ f.1⟩

theorem keepOpen (a : Ty) (w : Outer (Protected x r) a) (l : a.level d ≤ r) :
    Outer (Protected x r) (openAt u d a) := by
  induction a generalizing d with
  | atom | ref => contradiction
  | all _ ih => exact ih w l
  | arr a b =>
    change Protected x r (openAt u d a)
    change Protected x r a at w
    by_cases len : r ≤ a.rightLen
    · refine ⟨Or.inl (Nat.le_trans len (lenOpen a)),fun _ => ?_⟩
      rw [tailFixed a len (by simp only [level,forkCost] at l; split at l <;> omega)]
      exact w.2 len
    · obtain ⟨v,e⟩ := (w.1.resolve_left len).opened (u := u) (Nat.zero_le d)
      exact ⟨Or.inr v, fun h => False.elim (len (e ▸ h))⟩

theorem protects (p : Opens n a b k) (l : n ≤ r) (w : Outer (Protected x r) a) :
    Outer (Protected x r) b := by
  induction p with
  | nil => exact w
  | step h _ _ _ ih => exact ih (keepOpen _ w (Nat.le_trans h l))

/-- Specializing the maker at a projection cannot introduce a fresh atom
into that projection's first input type. -/
theorem freshMaker (lo : n ≤ s+1) (p : Reduced n Γ (maker s k) b q)
    (o : Opens n b (.arr a e) j) (v : Reduced n Δ (first s) a u)
    (f : b.ok (.fresh x)) : a.input.ok (.fresh x) := by
  have h : Protected x (s+1) a := protects o lo (protect b (wideMaker p) f)
  have z := Tail.arityLE v
  rw [Redirect.arityFirst] at z
  apply absent
  apply Classical.byContradiction
  intro ne
  exact present v ne (h.2 z)

end FrontierResearch.ScopePath

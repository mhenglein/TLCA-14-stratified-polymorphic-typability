import FrontierResearch.JointSupplyRead
import FrontierResearch.JointSupplyLeaf

namespace FrontierResearch.JointSupply
open Term Ty Redirect

def Fixes (n : Nat) (σ : Nat → Ty) (a : Ty) :=
  ∀ x, n < depth x a → σ x = .atom x

def Allowed (Γ : List Ty) (σ : Nat → Ty) :=
  ∀ x, σ x ≠ .atom x → Clean (.fresh x) Γ

/-- Peel the generalizations from an arrow and its opening at a call.
Only shallow atoms of the original arrow can have been replaced. -/
theorem peel (c : Closed (.arr a b)) (t : Trim n (.arr a b))
    (g : Closes n Γ (.arr a b) y j) (w : Proper n σ) (f : Fixes n σ y)
    (aσ : Allowed Γ σ)
    (o : Opens n (y.sub σ) (.arr u v) k) :
    ∃ τ, Allowed Γ τ ∧ Fixes n τ (.arr a b) ∧ u = a.sub τ ∧ v = b.sub τ := by
  induction g generalizing k σ with
  | nil =>
    rw [sub] at o
    cases o
    exact ⟨_,aσ,f,rfl,rfl⟩
  | @step x y _ fr l g ih =>
    have cy := (g.keep c t).1
    rw [sub] at o
    cases o with
    | @step r _ _ _ _ cr tr op =>
      rw [Tail.opening cy w] at op
      refine ih (w.put cr tr) ?_ ?_ op
      case refine_2 =>
        intro z h
        by_cases e : x = z
        · exact e ▸ fr
        · exact aσ z (by simpa [put,e] using h)
      intro z h
      have ne : x ≠ z := by
        rintro rfl
        have v := (of_decide_eq_true l).2
        rw [levelClose cy] at v
        omega
      rw [put,if_neg ne]
      exact f z (by rwa [depth,depthClose _ (Ne.symm ne)])

theorem instances (c : Closed (.arr a b)) (t : Trim n (.arr a b))
    (g : Closes n Γ (.arr a b) y j) (o : Opens n y (.arr u v) k) :
    ∃ τ, Allowed Γ τ ∧ Fixes n τ (.arr a b) ∧ u = a.sub τ ∧ v = b.sub τ := by
  apply peel c t g properAtom (fun _ _ => rfl) (fun _ h => (h rfl).elim) (k := k)
  rwa [subId]

theorem Fixes.input (f : Fixes (n+1) σ (.arr a b)) : Fixes n σ a := by
  intro x h
  apply f
  rw [depth,forkCost]
  split <;> omega

theorem Fixes.output (f : Fixes (n+1) σ (.arr a b)) : Fixes n σ b := by
  intro x h
  apply f
  rw [depth,forkCost]
  split <;> omega

theorem Fixes.all (f : Fixes 0 σ a) : a.sub σ = a := by
  induction a with
  | atom i => exact f i (by simp [depth])
  | ref => rfl
  | all _ ih => exact congrArg Ty.all (ih f)
  | arr a b l r =>
    have z : Fixes (0+1) σ (.arr a b) := fun x h => f x (by omega)
    rw [sub,l z.input,r z.output]

/-- In the domain of an order p+2 supplier, p initial domains may
vary. The extra arrow ensures that the terminal leaf is out of reach. -/
theorem Fixes.aligned (f : Fixes (p+1) σ a) (l : p+1 ≤ a.rightLen) :
    Aligned p a (a.sub σ) := by
  induction a generalizing p with
  | atom | ref => cases l
  | arr a b _ ih =>
    cases p with
    | zero =>
      rw [sub,f.input.all,f.output.all]
      exact .done
    | succ p =>
      exact .arr (ih f.output (Nat.le_of_succ_le_succ l))
  | all a ih =>
    have z := ih f l
    cases p with
    | zero =>
      have e : ∀ {u v}, Aligned 0 u v → u = v := by rintro _ _ ⟨⟩; rfl
      rw [sub,← e z]
      exact .done
    | succ => exact .all z

end FrontierResearch.JointSupply

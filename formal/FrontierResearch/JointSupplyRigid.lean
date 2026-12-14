import FrontierResearch.JointSupplyRead

namespace FrontierResearch.JointSupply
open Term Ty Redirect

/-- An occurrence of the named binder receives at least j arguments.
The occurrence can be strictly inside another argument or a lambda. -/
inductive Uses : Nat → Nat → Term → Prop where
  | here : Feed i j t → Uses i j t
  | left : Uses i j f → Uses i j (.app f t)
  | right : Uses i j t → Uses i j (.app f t)
  | body : Uses (i+1) j t → Uses i j (.lam t)

theorem Uses.bound (u : Uses i j t) (h : Deriv n Γ t b) (e : Γ[i]? = some a)
    (z : ends x a) : j ≤ a.rightLen := by
  induction u generalizing Γ b with
  | here f =>
    have := ((f.bound h e).2 x z).2
    omega
  | left _ ih =>
    obtain ⟨_,_,f,_⟩ := appParts h
    exact ih f e
  | right _ ih =>
    obtain ⟨_,_,_,w⟩ := appParts h
    exact ih w e
  | body _ ih =>
    generalize eq : Term.lam _ = s at h
    induction h with
    | var | app => cases eq
    | lam _ w => cases eq; exact ih w e
    | gen _ _ l | inst _ _ _ l => exact l e eq

def Fixes (n : Nat) (σ : Nat → Ty) (a : Ty) :=
  ∀ x, n < depth x a → σ x = .atom x

/-- Peel the generalizations from an arrow and its opening at a call.
Only shallow atoms of the original arrow can have been replaced. -/
theorem peel (c : Closed (.arr a b)) (t : Trim n (.arr a b))
    (g : Closes n Γ (.arr a b) y j) (w : Proper n σ) (f : Fixes n σ y)
    (o : Opens n (y.sub σ) (.arr u v) k) :
    ∃ τ, Fixes n τ (.arr a b) ∧ u = a.sub τ ∧ v = b.sub τ := by
  induction g generalizing k σ with
  | nil =>
    rw [sub] at o
    cases o
    exact ⟨_,f,rfl,rfl⟩
  | @step x y _ _ l g ih =>
    have cy := (g.keep c t).1
    rw [sub] at o
    cases o with
    | @step r _ _ _ _ cr tr op =>
      rw [Tail.opening cy w] at op
      apply ih (w.put cr tr) _ op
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
    ∃ τ, Fixes n τ (.arr a b) ∧ u = a.sub τ ∧ v = b.sub τ := by
  apply peel c t g properAtom (fun _ _ => rfl) (k := k)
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

theorem domainLong (s : Uses 0 (p+1) t) (c : Closed (.arr a b))
    (v : Reduced (p+2) (a::Γ) t b q)
    (m : Trim (p+2) (.arr a b)) (g : Closes (p+2) Γ (.arr a b) y j)
    (o : Opens (p+2) y (.arr u w) k) (l : p+1 ≤ u.rightLen) : p+1 ≤ a.rightLen := by
  rcases terminal c.1 with h | ⟨_,e⟩
  · obtain ⟨σ,_,rfl,_⟩ := instances c m g o
    rwa [Tail.localLength h] at l
  · exact s.bound v.forget rfl e

end FrontierResearch.JointSupply

import FrontierResearch.InheritProject

namespace FrontierResearch.Inherit
open Ty Term Uniform Redirect Third

/-- Select a first input and reopen all the binders around it.
The index names the binding to follow, even under lambdas. -/
inductive Site : Nat → Term → Term → Prop where
  | here : Site i (.app (.var i) u) u
  | fn : Site i t u → Site i (.app t v) u
  | arg : Site i t u → Site i (.app v t) u
  | body : Site (i+1) t u → Site i (.lam t) u

def Free (n : Nat) (t : Term) (a : Ty) := ∃ k, Deriv n (leavesEnv k) t a

theorem vacuous (w : Deriv n Γ t a) : Deriv n Γ t (.all a) := by
  obtain ⟨x,h⟩ := pickFresh (a::Γ)
  have f : Clean (.fresh x) Γ := fun _ e => h _ (List.mem_cons_of_mem _ e)
  have p := Deriv.gen f w
  rw [noClose (h _ List.mem_cons_self)] at p
  exact p

/-- A quantifier opened on the way to a call could change the
result but not this domain. Put it back, now vacuous. -/
theorem rebox (o : Opens n a b k) (l : Locked n a) (d : Deriv n Γ t b.face) :
    Deriv n Γ t a.face := by
  induction o with
  | nil => exact d
  | @step u b _ _ cost c _ _ ih =>
    obtain ⟨e,_,lock⟩ := miss b (l.2 cost) c l.1
    have z := ih lock d
    rw [e] at z
    exact vacuous z

theorem get (s : Site i t u) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some a)
    (m : DomainChain.Marked n x a) (pos : 1 ≤ n) :
    0 < left a ∧ Free n u a.face := by
  induction s generalizing Γ r q with
  | here =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    cases d with
    | app f v =>
      have g := Descent.fixed m.1 e f.forget
      rw [left] at g
      obtain ⟨_,o⟩ := lookupArrow f e
      exact ⟨by omega,Γ.length,(rebox o m.lock v.forget).free c pos (Nat.le_refl _)⟩
  | fn _ ih =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    cases d with | app f _ => exact ih f c e
  | arg _ ih =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    cases d with | app _ v => exact ih v c e
  | body _ ih =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    cases d with | lam cl _ v => exact ih v (List.forall_mem_cons.mpr ⟨cl,c⟩) e

theorem offer (s : Site 0 t u) (v : Reduced n Γ (.lam t) a q)
    (c : Clean (.scope 0) Γ) (l : DomainChain.Link n a) (h : ¬ Stuck n a)
    (pos : 1 ≤ n) : 2 ≤ left a ∧ Free n u a.face.face := by
  generalize eq : Term.lam t = y at v
  induction v with
  | var | app => cases eq
  | lam cl _ f =>
    cases eq
    rcases tipOr cl with e | ⟨_,z⟩
    · exact (h (.inr e)).elim
    obtain ⟨le,d⟩ := get s f (List.forall_mem_cons.mpr ⟨cl,c⟩) rfl
      ⟨z,DomainChain.allFixed l z⟩ pos
    exact ⟨Nat.succ_le_succ le,d⟩
  | @gen x _ _ _ _ _ _ _ ih =>
    obtain ⟨le,k,d⟩ := ih c l.back (fun z => h (closeStuck z)) eq
    have fresh : Clean (.fresh x) (leavesEnv k) := by
      intro a e
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp e
      exact True.intro
    rw [left,leftClose,face,face,faceClose,faceClose]
    exact ⟨le,k,.gen fresh d⟩
  | inst f => cases eq; exact (noOpenLambda f).elim

end FrontierResearch.Inherit

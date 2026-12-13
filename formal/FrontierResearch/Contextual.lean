import FrontierResearch.Ground
import FrontierResearch.Silent

namespace FrontierResearch.Silent
open Term

/-- The guarded terms can reduce internally or disappear. No context
can supply an extra argument to their contents before the eraser fires. -/
def guardTerm (t : Term) := Term.app (.lam ident) t

inductive Surround (R : Term → Term → Prop) : Term → Term → Prop where
  | var : Surround R (.var i) (.var i)
  | app : Surround R t u → Surround R a b → Surround R (.app t a) (.app u b)
  | lam : Surround R t u → Surround R (.lam t) (.lam u)
  | hide : R a b → Scoped 0 a → Scoped 0 b → Surround R (guardTerm a) (guardTerm b)

theorem Surround.refl (t : Term) : Surround R t t := by
  induction t with
  | var => exact .var
  | lam _ h => exact .lam h
  | app _ _ l r => exact .app l r

theorem Surround.renamed (s : Surround R t u) (ρ : Nat → Nat) :
    Surround R (t.ren ρ) (u.ren ρ) := by
  induction s generalizing ρ with
  | var => exact .var
  | lam _ h => exact .lam (h _)
  | app _ _ l r => exact .app (l _) (r _)
  | hide q x y =>
    simp only [guardTerm,ren,x.keepRen (by simp),y.keepRen (by simp)]
    exact .hide q x y

theorem Surround.replaced (s : Surround R t u) (e : ∀ i, Surround R (σ i) (τ i)) :
    Surround R (t.subst σ) (u.subst τ) := by
  induction s generalizing σ τ with
  | var => exact e _
  | app _ _ l r => exact .app (l e) (r e)
  | lam _ h =>
    apply Surround.lam
    apply h
    intro i
    cases i with
    | zero => exact .var
    | succ j => exact (e j).renamed Nat.succ
  | hide q x y =>
    simp only [guardTerm,subst,x.keepSub (by simp),y.keepSub (by simp)]
    exact .hide q x y

theorem Surround.uses (s : Surround R t u) (i : Nat) : Uses i t = Uses i u := by
  induction s generalizing i with
  | var => rfl
  | lam _ h => rw [Uses,Uses,h]
  | app _ _ l r => rw [Uses,Uses,l,r]
  | hide _ x y =>
    simp only [guardTerm,Uses,outsideEmpty x (Nat.zero_le _),outsideEmpty y (Nat.zero_le _)]

theorem Surround.shape (s : Surround R t u) (h : Bisim R) : Shape t u := by
  induction s with
  | var => trivial
  | lam _ l => exact l
  | app _ _ l r => exact ⟨l,r⟩
  | hide q _ _ => exact ⟨True.intro,(h q).1⟩

theorem Surround.finalEq (s : Surround R t u) (f : Final t) : t = u := by
  induction s with
  | var => rfl
  | lam _ h => rw [h (fun _ _ p => f (.body p))]
  | app _ _ l r =>
    rw [l (fun _ _ p => f (.fn p)),r (fun _ _ p => f (.arg p))]
  | hide => exact (f .root).elim

theorem Surround.forward (s : Surround R t u) (h : Bisim R) (z : Beta t p a) :
    ∃ b, Beta u p b ∧ RedexUses t p = RedexUses u p ∧ Surround R a b := by
  induction z generalizing u with
  | root =>
    cases s with
    | app f x =>
      cases f with
      | lam l =>
        refine ⟨_,.root,?_,l.replaced ?_⟩
        · simp only [RedexUses,At,l.uses]
        · intro i
          cases i with
          | zero => exact x
          | succ _ => exact .var
    | hide q x y => exact ⟨_,.root,rfl,.refl ident⟩
  | body z ih =>
    cases s with
    | lam a =>
      obtain ⟨_,b,c,d⟩ := ih a
      exact ⟨_,.body b,c,.lam d⟩
  | fn z ih =>
    cases s with
    | app f a =>
      obtain ⟨_,b,c,d⟩ := ih f
      exact ⟨_,.fn b,c,.app d a⟩
    | hide =>
      have i : Final (.lam ident) := Final.var.lam.lam
      exact (i z).elim
  | arg z ih =>
    cases s with
    | app f a =>
      obtain ⟨_,b,c,d⟩ := ih a
      exact ⟨_,.arg b,c,.app f d⟩
    | hide q x y =>
      obtain ⟨_,b,c,d⟩ := (h q).2.2.2.1 z
      exact ⟨_,.arg b,c,.hide d (x.step z) (y.step b)⟩

theorem Surround.reverse (s : Surround R t u) : Surround (fun a b => R b a) u t := by
  induction s with
  | var => exact .var
  | lam _ l => exact .lam l
  | app _ _ l r => exact .app l r
  | hide q x y => exact .hide q y x

theorem Bisim.reverse (h : Bisim R) : Bisim (fun a b => R b a) := by
  intro a b s
  obtain ⟨sh,fi,e,l,r⟩ := h s
  refine ⟨?_,fi.symm,fun f => (e (fi.mpr f)).symm,?_,?_⟩
  · clear e l r fi s h
    induction a generalizing b with
    | var => cases b <;> simp_all [Shape]
    | lam _ ih => cases b <;> simp_all [Shape]
    | app _ _ i j => cases b <;> simp_all [Shape]
  · intro p w z
    obtain ⟨_,d,v,u⟩ := r z
    exact ⟨_,d,v.symm,u⟩
  · intro p w z
    obtain ⟨_,d,v,u⟩ := l z
    exact ⟨_,d,v.symm,u⟩

theorem Bisim.surround (h : Bisim R) : Bisim (Surround R) := by
  intro a b s
  refine ⟨s.shape h,?_,s.finalEq,fun _ _ z => s.forward h z,?_⟩
  · constructor
    · intro f p w z
      obtain ⟨_,e,_⟩ := s.reverse.forward h.reverse z
      exact f e
    · intro f p w z
      obtain ⟨_,e,_⟩ := s.forward h z
      exact f e
  · intro p w z
    obtain ⟨_,d,e,q⟩ := s.reverse.forward h.reverse z
    exact ⟨_,d,e.symm,q.reverse⟩

/-- The testing term can be open and can mention the hole (free slot
zero) under arbitrary binders, any number of times. -/
def Tested (t u : Term) : Prop :=
  ∀ c : Term, Same (c.subst (single t)) (c.subst (single u))

theorem Same.guarded (s : Same t u) (x : Scoped 0 t) (y : Scoped 0 u) :
    Tested (guardTerm t) (guardTerm u) := by
  obtain ⟨R,h,p⟩ := s
  intro c
  refine ⟨Surround R,(Surround.refl c).replaced ?_,p.surround⟩
  intro i
  cases i with
  | zero => exact .hide h x y
  | succ _ => exact .var

end FrontierResearch.Silent

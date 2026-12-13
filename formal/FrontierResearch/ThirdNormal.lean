import FrontierResearch.ThirdShape

namespace FrontierResearch.Third
open Ty Term Uniform Relay Switch

def power : Nat → Term
  | 0 => .var 0
  | k+1 => .app (.var 1) (power k)

def church (k : Nat) : Term := .lam (.lam (power k))

/-- Each variable used here has a shallow type and keeps it.
Generalizing a name from the environment would violate freshness. -/
theorem lookup (s : Shallow a) (e : Γ[i]? = some a)
    (d : Reduced n Γ (.var i) b q) : b = a := by
  generalize eq : Term.var i = t at d
  induction d with
  | var v => cases eq; rw [e] at v; exact (Option.some.inj v).symm
  | app | lam => cases eq
  | gen f l _ ih =>
    cases ih e eq
    have ca : Closed a := by cases s <;> simp [ok,Guard.atomOK]
    have v := (of_decide_eq_true l).1
    rw [levelClose ca,depthFresh (f a (List.mem_of_getElem? e))] at v
    omega
  | inst _ _ _ _ ih =>
    have h := ih e eq
    cases s <;> cases h

/-- A neutral arrow in this two-variable context has to be f. -/
theorem function (c : Scoped 2 t) (f : Final t) (ne : arity t = 0)
    (d : Reduced n (.atom x :: .arr (.atom x) (.atom y) :: Γ) t (.arr a b) q) :
    t = .var 1 ∧ a = .atom x ∧ b = .atom y := by
  induction t generalizing a b q with
  | var i =>
    have le : i < 2 := c
    have or : i = 0 ∨ i = 1 := by omega
    rcases or with rfl | rfl
    · cases lookup (.point x) rfl d
    · have h := lookup (.edge x y) rfl d
      cases h
      exact ⟨rfl,rfl,rfl⟩
  | lam => simp [arity] at ne
  | app _ _ ih _ =>
    obtain ⟨_,_,_,_,s,o,r,_⟩ := d.decompose
    cases s with
    | app l _ =>
      obtain ⟨_,_,e⟩ := ih c.1 (fun _ _ h => f (.fn h)) (noHeadLambda f) l
      cases r
      rw [e] at o
      cases o

theorem numeral (c : Scoped 2 t) (f : Final t)
    (d : Reduced n (.atom x :: .arr (.atom x) (.atom y) :: Γ) t (.atom z) q) :
    ∃ k, t = power k := by
  induction t generalizing z q with
  | var i =>
    have le : i < 2 := c
    have or : i = 0 ∨ i = 1 := by omega
    rcases or with rfl | rfl
    · exact ⟨0,rfl⟩
    · cases lookup (.edge x y) rfl d
  | lam =>
    obtain ⟨_,_,_,_,s,o,r,_⟩ := d.decompose
    cases s with
    | lam => cases r; cases o
  | app _ _ _ ih =>
    obtain ⟨_,_,_,_,s,_,_,_⟩ := d.decompose
    cases s with
    | app l r =>
      obtain ⟨e,h,_⟩ := function c.1 (fun _ _ w => f (.fn w)) (noHeadLambda f) l
      rw [h] at r
      obtain ⟨k,u⟩ := ih c.2 (fun _ _ w => f (.arg w)) r
      exact ⟨k+1,by rw [e,u]; rfl⟩

theorem classify (c : Scoped 0 v) (f : Final v) (d : Joint 3 dup ident v) :
    v = ident ∨ ∃ k, v = church k := by
  have lead : ∃ t, v = .lam t := by
    cases v with
    | lam t => exact ⟨t,rfl⟩
    | var | app =>
      obtain ⟨_,_,h,_⟩ := HeadBalance.head c f rfl
      omega
  obtain ⟨t,rfl⟩ := lead
  have clean : Final t := fun _ _ h => f (.body h)
  by_cases z : arity t = 0
  · obtain ⟨i,k,e,s⟩ := HeadBalance.head (d := 1) c clean z
    have hi : i = 0 := by omega
    subst i
    have hk := HeadBalance.balance (.done s) d
    subst k
    cases s
    exact .inl rfl
  obtain ⟨Γ,b,e,_,s,r,_,h⟩ := shared d
  have eq := lookup s rfl h
  subst e
  obtain ⟨_,w⟩ := bodyAt r
  cases t with
  | var | app => exact (z rfl).elim
  | lam t =>
    cases s with
    | point =>
      obtain ⟨_,_,_,_,l,o,g,_⟩ := w.decompose
      cases l with
      | lam => cases g; cases o
    | edge x y =>
      obtain ⟨_,m⟩ := bodyAt w
      obtain ⟨k,u⟩ := numeral c (fun _ _ b => clean (.body b)) m
      exact .inr ⟨k,by rw [u]; rfl⟩

end FrontierResearch.Third

import FrontierResearch.FirstDescent
import FrontierResearch.ThirdExact

namespace FrontierResearch.Descent
open Ty Term Uniform Relay Third Switch

/-- A variable used with another variable as its first argument.
Both slots refer to the chosen enclosing binders. -/
inductive Edge : Nat → Nat → Term → Prop where
  | here : Edge i j (.app (.var i) (.var j))
  | fn : Edge i j t → Edge i j (.app t u)
  | arg : Edge i j u → Edge i j (.app t u)
  | body : Edge (i+1) (j+1) u → Edge i j (.lam u)

theorem shorter (s : Edge i j t) (d : Deriv n Γ t b)
    (h : Γ[i]? = some a) (e : Γ[j]? = some r) (z : tip x a) :
    left r < left a := by
  induction d generalizing i j with
  | var => cases s
  | lam _ _ ih => cases s with | body q => exact ih q h e
  | app f u l p =>
    cases s with
    | here =>
      rw [← fixed z h f,left]
      exact Nat.lt_succ_of_le (grows u e)
    | fn q => exact l q h e
    | arg q => exact p q h e
  | gen _ _ ih | inst _ _ _ ih => exact ih s h e

/-- Reopen the identity's generalizations at their original fresh
names. The second binder inherits the leaf in the first domain. -/
theorem twoBinders (i : Reduced n Γ ident a q)
    (v : Reduced n Γ (.lam (.lam t)) a w) (c : Clean (.scope 0) Γ)
    (h : ¬ Stuck n a) :
    ∃ b r u p x, Reduced n (r :: b :: Γ) t u p ∧ tip x r ∧
      left b = left r + 1 ∧ left r + 3 ≤ n := by
  generalize e : ident = y at i
  induction i generalizing w with
  | var | app => cases e
  | @lam b _ _ _ _ cb _ f =>
    cases e
    rcases tipOr cb with z | ⟨x,z⟩
    · exact (h (.inr z)).elim
    have lt := Nat.lt_of_not_ge (fun y => h (.inl y))
    rw [left] at lt
    obtain ⟨_,d⟩ := bodyAt v
    have g := tipUse f.forget (a := b) rfl z
    obtain ⟨r,u,p,k,s,l⟩ := binder d g
    have j := fixed z rfl f.forget
    exact ⟨b,r,u,p,x,k,s,by omega,by omega⟩
  | gen _ cost d ih =>
    obtain ⟨_,w⟩ := reopen v c (d.forget.closed c) (of_decide_eq_true cost).2
    exact ih w c (fun s => h (closeStuck s)) e
  | inst d => cases e; exact (noOpenLambda d).elim

/-- The second binder cannot take either of the two variables as
its first argument, even in a subterm which is about to disappear. -/
theorem noBack (d : Joint n dup ident (.lam (.lam t))) :
    ¬ Edge 0 1 t ∧ ¬ Edge 0 0 t ∧ ∀ j, Follow 0 j t → j+3 ≤ n := by
  obtain ⟨Γ,a,_,c,h,i,v⟩ := d
  obtain ⟨_,r⟩ := normalize h c
  obtain ⟨_,p⟩ := normalize i c
  obtain ⟨_,q⟩ := normalize v c
  obtain ⟨_,w⟩ := bodyAt r
  obtain ⟨b,f,_,_,_,s,z,e,le⟩ := twoBinders p q (pruneClean c) (freeLeft w)
  refine ⟨fun y => ?_,fun y => ?_,fun j y => ?_⟩
  · have lt := shorter (r := b) y s.forget rfl rfl z
    omega
  · exact Nat.lt_irrefl _ (shorter (r := f) y s.forget rfl rfl z)
  · have l := bound y s rfl z
    omega

theorem flipAlone : Typable 2 (.app dup flip) := by
  have c : Closed bottom := Nat.zero_lt_one
  have x : Deriv 2 [bottom,.atom 0] (.var 0) bottom := .var rfl
  have y : Deriv 2 [bottom,.atom 0] (.var 1) (.atom 0) := .var rfl
  have f := fromLeaf x (a := .arr (.atom 0) bottom) (by decide) ⟨True.intro,c⟩
  exact consume (k := 0) (.lam c (.app f y)) ⟨c,c⟩ ⟨True.intro,True.intro⟩

/-- The swapped term costs two on its own. Requiring the same
input as the identity is impossible, independently of the order. -/
theorem flipOrder (k n : Nat) :
    Typable n (test k dup ident flip) ↔ k+2 ≤ n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have le : max 1 n ≤ k+1 := by omega
    have j := common (n := max 1 n) (by omega) le ((withoutWrapper (by omega)).mp (monotone (by omega) h))
    exact (noBack j).1 .here
  · intro le
    exact (independent le).mpr
      ⟨⟨[],_,by simp [Clean],projectionType 0 n⟩,monotone (by omega) flipAlone⟩

end FrontierResearch.Descent

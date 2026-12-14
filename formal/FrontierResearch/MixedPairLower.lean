import FrontierResearch.MixedPairList

namespace FrontierResearch.MixedPair
open Term Ty Span Overlap Word Shell

theorem replaceSlot {r : Nat → Nat} (x : Inputs n m (fun i => first (r i)) Γ a)
    (l : i < m) (v : Deriv n (env m a Γ) (.var i) b) :
    Deriv n (env m a Γ) (first (r i)) b := by
  have t := x.supplier l
  rw [Overlap.lift,firstRen] at t
  exact Overlap.replace .hit v (lookup l) t x.allClean

theorem coupled {r : Nat → Nat} (x : Inputs n m (fun i => first (r i)) Γ a)
    (u : Reduced n (env m a Γ) (.var i) b p)
    (v : Reduced n (env m a Γ) (.var j) b q)
    (l : i < m) (h : j < m) (f : n ≤ r i+1) (d : n ≤ (a i).input.rightLen) :
    r i = r j := by
  have g := x.allClean
  obtain ⟨c,z,op,_⟩ := Fixed.restore (env m a Γ) (u.trim x.allTrim) (u.forget.closed g)
  obtain ⟨_,t⟩ := Tail.openAll op g u
  obtain ⟨_,w⟩ := Tail.openAll op g v
  have same := sameInput t.forget g (lookup l) (x.lock l ⟨_,0,f,.nil⟩)
  rw [← same] at d
  have left := replaceSlot x l t.forget
  have right := replaceSlot x h w.forget
  have bnd := Grow.exposed (.refl _) left g
  rw [Redirect.arityFirst] at bnd
  cases c with
  | atom | ref => cases bnd
  | all => cases z
  | arr a b =>
    have e := exposedFirst (.refl _) g left d
    have e' := exposedFirst (.refl _) g right d
    omega

/-- Only r and x need locked first inputs. The y supplier
has at least n lambdas. The arity at z is arbitrary. -/
theorem necessary (lc : n ≤ c+1) (la : n ≤ a+1) (le : n ≤ e+1)
    (h : Typable n (listTerm (row c a b e) triple)) : a = b := by
  obtain ⟨Γ,s,z,p,g,v⟩ := unpack (m := 4) (u := fun i => first (row c a b e i))
    (b := .lam (collect triple)) h
  have one : call 0 1 ∈ triple := by simp [triple,pair]
  have two : call 0 2 ∈ triple := by simp [triple,pair]
  obtain ⟨_,x⟩ := read g v one lc
  obtain ⟨_,y⟩ := read g v two lc
  obtain ⟨_,w⟩ := read g v (show call 1 3 ∈ triple from List.mem_cons_self) la
  have len := Grow.exposed (.refl _) (replaceSlot g (by decide) w.forget) g.allClean
  rw [Redirect.arityFirst] at len
  exact coupled g x y (by decide) (by decide) la (Nat.le_trans le len)

end FrontierResearch.MixedPair

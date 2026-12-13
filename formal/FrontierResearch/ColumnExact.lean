import FrontierResearch.ColumnBuild
import FrontierResearch.ColumnNecessary

namespace FrontierResearch.Column
open Term Ty Uniform Relay

/-- Compare just the returned entries. The selected position need
not be first. The two rows may differ everywhere else. -/
theorem exactOrder (pos : 2 ≤ n) (l w l' w' : List Bool) (el : l.length = l'.length)
    (ew : w.length = w'.length) (size : min (w.length+1) n ≤ m+1) (i j : Bool) :
    Typable n (test m l.length w.length (l ++ i :: w) (l' ++ j :: w')) ↔
    i = j ∨ w.length + 2 ≤ n := by
  constructor
  · intro d
    by_cases h : w.length + 2 ≤ n
    · exact .inr h
    · exact .inl (necessary l w l' w' el ew (by omega) (by omega) d)
  · rintro (rfl | h)
    · exact joined pos m l w l' w' el ew _
    · exact separate pos m l w l' w' el ew _ _ h

/-- For the ordinary contractum no two entries need a common type.
Each occurrence can use its own sequence of ignored arguments. -/
def pad (m : Nat) (a : Ty) : List Bool → Ty
  | [] => a
  | b :: l => .arr (value m b) (pad m a l)

theorem padClosed (c : Closed a) (m : Nat) (l : List Bool) : Closed (pad m a l) := by
  induction l with
  | nil => exact c
  | cons b _ ih => exact ⟨valueClosed m b,ih⟩

theorem takeRow (m : Nat) (l : List Bool) (d : Deriv n Γ f (pad m a l)) :
    Deriv n Γ (feed m f l) a := by
  induction l generalizing f with
  | nil => exact d
  | cons _ _ ih => exact ih (.app d (provide _ _))

theorem waitRow (m : Nat) (l : List Bool) (d : Deriv n Γ (first k) a) (c : Clean (.scope 0) Γ) :
    Deriv n Γ (wrap l.length (first k)) (pad m a l) := by
  induction l with
  | nil => exact d
  | cons b l ih =>
    have z := ih.shift (b := value m b) c
    rw [shift,wrapRen _ (firstRen _)] at z
    exact .lam (valueClosed m b) z

theorem delayRow (m : Nat) (w : List Bool) (c : Closed a) :
    Deriv n [] (first w.length) (.arr a (pad m a w)) := by
  suffices ∀ i Γ, Clean (.scope 0) Γ → Γ[i]? = some a →
      Deriv n Γ (delay i w.length) (pad m a w) by
    exact .lam c (this 0 _ (by simp [Clean,c]) rfl)
  induction w with
  | nil => exact fun _ _ _ e => .var e
  | cons b w ih =>
    intro i Γ g e
    exact .lam (valueClosed m b)
      (ih (i+1) _ (List.forall_mem_cons.mpr ⟨valueClosed m b,g⟩) e)

theorem alone (l w : List Bool) (d : Deriv n [] (item m i) a) :
    Deriv n [] (feed m (wrap l.length (first w.length)) (l ++ i :: w)) a := by
  rw [feedAppend,feed]
  have c : Clean (.scope 0) [] := by simp [Clean]
  have p := waitRow m l (delayRow m w (n := n) (d.closed c)) c
  exact takeRow m w (.app (takeRow m l p) d)

theorem after (m : Nat) (l w l' w' : List Bool) (el : l.length = l'.length)
    (ew : w.length = w'.length) (i j : Bool)
    (b : Beta (test m l.length w.length (l ++ i :: w) (l' ++ j :: w')) p t) :
    Typable 0 t := by
  obtain ⟨_,rfl⟩ := (singleRedex _ _ _ _ _).2 b
  let a := value m j
  have d : Deriv 0 [] (item m j) a := provide _ _
  have c : Clean (.scope 0) [] := by simp [Clean]
  have g := d.closed c
  have v := alone l' w' d
  rw [← el,← ew] at v
  cases i
  · have y : Deriv 0 [] (item m false) (.arr a a) := .lam g (.var rfl)
    exact ⟨_,_,c,.app (alone l w y) v⟩
  · have y : Deriv 0 [] (item m true) (.arr a (selector m)) := by
      rw [item,if_pos rfl,constantDiscard]
      exact .lam g ((projectionType _ _).shift c)
    exact ⟨_,_,c,.app (alone l w y) v⟩

/-- Contract the root. Can both sides of the resulting application
reach one and the same normal form by ordinary strong beta steps? -/
def sameAnswer (t : Term) :=
  ∃ a b y, Beta t [] (.app a b) ∧ Final y ∧ Run a y ∧ Run b y

theorem answer (m : Nat) (l w l' w' : List Bool) (el : l.length = l'.length)
    (ew : w.length = w'.length) (i j : Bool) :
    sameAnswer (test m l.length w.length (l ++ i :: w) (l' ++ j :: w')) ↔ i = j := by
  have root := singleRedex m l.length w.length (l ++ i :: w) (l' ++ j :: w')
  have left := routeChain m l w (itemFinal m i)
  have right := routeChain m l' w' (itemFinal m j)
  rw [← el,← ew] at right
  rw [feedAppend,feedAppend,feed,feed] at root
  constructor
  · rintro ⟨_,_,_,b,f,⟨_,s⟩,⟨_,t⟩⟩
    obtain ⟨_,eq⟩ := root.2 b
    cases eq
    have eq := (left.maximal s f).2.symm.trans (right.maximal t f).2
    cases i <;> cases j <;> first | rfl | cases eq
  · rintro rfl
    exact ⟨_,_,_,root.1,itemFinal _ _,⟨_,left.path.1⟩,⟨_,right.path.1⟩⟩

/-- Uniform in the order. The right hand side only counts how long
the returned input waits and compares two ordinary computations. -/
theorem operational (pos : 2 ≤ n) (l w l' w' : List Bool) (el : l.length = l'.length)
    (ew : w.length = w'.length) (size : min (w.length+1) n ≤ m+1) (i j : Bool) :
    let t := test m l.length w.length (l ++ i :: w) (l' ++ j :: w')
    Typable n t ↔ sameAnswer t ∨ w.length + 2 ≤ n := by
  dsimp only
  rw [answer m l w l' w' el ew, exactOrder pos l w l' w' el ew size]

end FrontierResearch.Column

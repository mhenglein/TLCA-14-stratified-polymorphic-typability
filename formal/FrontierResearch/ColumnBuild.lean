import FrontierResearch.ColumnRun

namespace FrontierResearch.Column
open Term Ty Switch Uniform

/-- Each of the two possible entries accepts an arbitrary input at two. -/
def value (m : Nat) (j : Bool) := if j then waitFor 1 (selector m) else selector 0

def result (m : Nat) (j : Bool) (a : Ty) := if j then selector m else a

theorem valueClosed (m : Nat) (j : Bool) : Closed (value m j) := by
  cases j
  · exact selectorClosed _
  · exact waitClosed _ (selectorClosed _)

theorem provide (m : Nat) (j : Bool) : Deriv n Γ (item m j) (value m j) := by
  suffices h : Deriv n [] (item m j) (value m j) by
    have z := h.move (Δ := Γ) (ρ := id) (by simp [Clean]) (by simp)
    rwa [renId] at z
  cases j
  · exact projectionType 0 n
  · rw [item,if_pos rfl,constantDiscard]
    exact (projectionType _ _).discard (by simp [Clean])

theorem useValue (pos : 2 ≤ n) (h : Deriv n Γ t (value m j)) (c : Closed a) :
    Deriv n Γ t (.arr a (result m j a)) := by
  cases j
  · exact startCall (k := 0) h pos c
  · exact skipCall (r := 0) h pos (selectorClosed m) c

theorem waitPrefix (h : Deriv n Γ (first k) a) (c : Clean (.scope 0) Γ) (r : Nat) :
    Deriv n Γ (wrap r (first k)) (waitFor r a) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have d := ih.discard c
    rw [Term.discard,shift,wrapRen _ (firstRen _)] at d
    exact d

theorem skipRow (pos : 2 ≤ n) (ca : Closed a) (m : Nat) (l : List Bool)
    (h : Deriv n Γ f (waitFor l.length a)) : Deriv n Γ (feed m f l) a := by
  induction l generalizing f with
  | nil => exact h
  | cons j l ih => exact ih (.app (skipCall h pos ca (valueClosed m j)) (provide _ _))

theorem fixedCall (pos : 2 ≤ n) (m : Nat) (l w : List Bool) (j : Bool)
    (h : Deriv n Γ f (waitFor l.length (.arr (value m j) (waitFor w.length (value m j))))) :
    Deriv n Γ (feed m f (l ++ j :: w)) (value m j) := by
  rw [feedAppend,feed]
  have c := valueClosed m j
  exact skipRow pos c m w (.app (skipRow (a := .arr (value m j) (waitFor w.length (value m j))) pos ⟨c,waitClosed _ c⟩ m l h) (provide _ _))

theorem joined (pos : 2 ≤ n) (m : Nat) (l w l' w' : List Bool)
    (el : l.length = l'.length) (ew : w.length = w'.length) (i : Bool) :
    Typable n (test m l.length w.length (l ++ i :: w) (l' ++ i :: w')) := by
  have c := valueClosed m i
  have g : Clean (.scope 0) [] := by simp [Clean]
  have s := waitPrefix (monoFirst (n := n) w.length g c) g l.length
  have x : Deriv n (waitFor l.length (.arr (value m i) (waitFor w.length (value m i))) :: [])
      (.var 0) (waitFor l.length (.arr (value m i) (waitFor w.length (value m i)))) := .var rfl
  have u := fixedCall pos m l w i x
  have v := fixedCall pos m l' w' i (by rw [← el,← ew]; exact x) (f := .var 0)
    (Γ := [waitFor l.length (.arr (value m i) (waitFor w.length (value m i)))])
  exact ⟨_,_,g,.app (.lam (s.closed g) (.app (useValue pos u c) v)) s⟩

theorem openCall (pos : 2 ≤ n) (m : Nat) (l w : List Bool) (j : Bool)
    (cost : w.length + 2 ≤ n) (h : Deriv n Γ f (waitFor l.length (selector w.length))) :
    Deriv n Γ (feed m f (l ++ j :: w)) (value m j) := by
  rw [feedAppend,feed]
  have c := valueClosed m j
  have z := skipRow pos (selectorClosed _) m l h
  exact skipRow pos c m w (.app (startCall z cost c) (provide _ _))

/-- Above the threshold the selected entries need not agree. -/
theorem separate (pos : 2 ≤ n) (m : Nat) (l w l' w' : List Bool)
    (el : l.length = l'.length) (ew : w.length = w'.length) (i j : Bool)
    (cost : w.length+2 ≤ n) :
    Typable n (test m l.length w.length (l ++ i :: w) (l' ++ j :: w')) := by
  have g : Clean (.scope 0) [] := by simp [Clean]
  have s := waitPrefix (projectionType w.length n) g l.length
  let a := waitFor l.length (selector w.length)
  have x : Deriv n [a] (.var 0) a := .var rfl
  have u := openCall pos m l w i cost x
  have v := openCall (f := .var 0) (Γ := [a]) pos m l' w' j (by omega)
    (by rw [← el,← ew]; exact x)
  exact ⟨_,_,g,.app (.lam (s.closed g) (.app (useValue pos u (valueClosed m j)) v)) s⟩

end FrontierResearch.Column

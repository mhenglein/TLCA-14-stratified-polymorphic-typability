import FrontierResearch.PairExtract

namespace FrontierResearch.Pair
open Term Ty Word Difference Switch Hide ManyCalls

def Ready (n m k : Nat) (v : Term) (A : Ty) :=
  ∃ a : Nat → Ty, A = arrow m a answer ∧ Deriv n [] v A ∧
    ∀ i, Deriv n [] (first k) (a i)

theorem prepare (pos : 1 ≤ n) (p : Fits m g) (q : Fits m h)
    (ok : k+2 ≤ n ∨ Balanced (g ++ h)) :
    ∃ A, Ready n m k (table m g) A ∧ Ready n m k (table m h) A := by
  obtain ⟨a,d,e⟩ := assign k n (g ++ h) ok
  have c i := (d i).closed (by simp [Clean])
  exact ⟨arrow m a answer,⟨a,rfl,tableAt pos p c
    (fun _ w => e _ (List.mem_append_left _ w)),d⟩,
    ⟨a,rfl,tableAt pos q c (fun _ w => e _ (List.mem_append_right _ w)),d⟩⟩

def select (k : Nat) (A : Ty) := Ty.arr A (pad k A)

theorem Ready.passive (a : Ready n m k u A) (p : Deriv n Γ f (select k A)) :
    Deriv n Γ (.app f u) (pad k A) := by
  obtain ⟨_,_,v,_⟩ := a
  exact .app p (weakenClosed v)

theorem Ready.active (a : Ready n m k u A) (p : Deriv n Γ f (select k A)) :
    Deriv n Γ (read m k f u) answer := by
  have z := Used.along k (a.passive p)
  obtain ⟨_,rfl,_,d⟩ := a
  exact supply z (fun i _ => weakenClosed (d i))

theorem Ready.first (a : Ready n m k u A) :
    Deriv n [] (first k) (select k A) := by
  obtain ⟨_,_,v,_⟩ := a
  exact padFirst k (v.closed (by simp [Clean]))

def observe (k : Nat) (A : Ty) := Ty.arr (pad k A) (.arr answer bottom)

theorem Ready.clean (a : Ready n m k u A) : Closed (observe k A) := by
  have b : Closed bottom := Nat.zero_lt_one
  exact ⟨(a.first.closed (by simp [Clean])).2,⟨b,b⟩,b⟩

theorem build (a : Ready n m k u A) (b : Ready n m k v A) :
    Typable n (test m k u v) := by
  let Γ := [observe k A, select k A]
  have p : Deriv n Γ (.var 1) (select k A) := .var rfl
  exact ⟨[],_,by simp [Clean],.app (.lam (a.first.closed (by simp [Clean]))
    (.lam a.clean (.app (.app (.var rfl) (a.passive p)) (b.active p)))) a.first⟩

/-- The two arguments may be arbitrary graphs on the same slots. -/
theorem exact (pos : 1 ≤ n) (a : Fits m g) (b : Fits m h) :
    Typable n (test m k (table m g) (table m h)) ↔ k+2 ≤ n ∨ Balanced (g ++ h) := by
  constructor
  · intro z
    by_cases l : n ≤ k+1
    · exact .inr (necessary l a b z)
    · exact .inl (by omega)
  · intro ok
    obtain ⟨_,x,y⟩ := prepare pos a b ok
    exact build x y

end FrontierResearch.Pair

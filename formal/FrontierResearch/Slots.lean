import FrontierResearch.Syntax

namespace FrontierResearch

/-- Exactly the number of initial slots the term can read. -/
def slots : Term → Nat
  | .var i => i+1
  | .lam p => slots p - 1
  | .app p q => max (slots p) (slots q)

theorem cutEnv (h : Deriv n Γ t a) (le : slots t ≤ k) :
    Deriv n (Γ.take k) t a := by
  induction h generalizing k with
  | var e =>
    rw [slots] at le
    exact .var (by rw [List.getElem?_take]; simp [show _ < k from le,e])
  | lam c _ p =>
    rw [slots] at le
    exact .lam c (p (k := k+1) (by omega))
  | app _ _ i j =>
    rw [slots] at le
    exact .app (i (by omega)) (j (by omega))
  | gen g _ i =>
    exact .gen (fun a e => g a (List.mem_of_mem_take e)) (i le)
  | inst _ cost c i => exact .inst (i le) cost c

theorem enough (h : Deriv n Γ t a) : slots t ≤ Γ.length := by
  induction h with
  | var e => rw [slots]; exact (List.getElem?_eq_some_iff.mp e).choose
  | lam _ _ p => rw [slots]; simp only [List.length_cons] at p; omega
  | app _ _ i j => rw [slots]; omega
  | gen _ _ p | inst _ _ _ p => exact p

end FrontierResearch

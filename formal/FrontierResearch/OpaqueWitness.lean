import FrontierResearch.HiddenRoot

namespace FrontierResearch.Opaque
open Term Ty Hide

/-- The index i is the parameter to be duplicated, j counts unused binders. -/
def twice (i : Nat) : Nat → Term
  | 0 => .app (.var i) (.var i)
  | j+1 => .lam (twice (i+1) j)

def witness (k : Nat) := Term.app (.lam (twice 0 k)) (first k)

theorem call (i j : Nat) : SelfCall i (twice i j) := by
  induction j generalizing i with
  | zero => exact .here
  | succ _ ih => exact .under (ih _)

theorem bad (le : n ≤ k+1) : ¬ Typable n (witness k) :=
  projectionBarrier (call _ _) le

theorem normal (i j : Nat) : Final (twice i j) := by
  induction j generalizing i with
  | zero => exact Final.var.app .var rfl
  | succ _ ih => exact (ih _).lam

theorem inScope (i j : Nat) : Scoped (i+1) (twice i j) := by
  induction j generalizing i with
  | zero => exact ⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩
  | succ _ ih => exact ih _

theorem closed (k : Nat) : Scoped 0 (witness k) :=
  ⟨inScope _ _, Silent.firstScoped _⟩

theorem substitute (i j : Nat) (σ : Nat → Term) (e : σ i = first k) :
    (twice i j).subst σ = wrap j (.app (first k) (first k)) := by
  induction j generalizing i σ with
  | zero => simp [twice,subst,e,wrap]
  | succ _ ih =>
    rw [twice,subst,wrap,ih (i+1) (liftTerms σ)]
    rw [liftTerms,e,shift,firstRen]

theorem only (k : Nat) : OnlyRoot (witness k) (wrap k (.app (first k) (first k))) := by
  have h := onlyBeta (normal 0 k) (Silent.firstFinal k)
  rw [substitute 0 k (single (first k)) (k := k) rfl] at h
  exact h

/-- The inner copy takes an identity domain. The outer copy takes
the entire type of the inner one. Neither needs an opening. -/
def inner (k : Nat) := Ty.arr polyId (pad k polyId)

theorem small (k : Nat) : Deriv n Γ (first k) (inner k) :=
  weakenClosed (padFirst _ (a := polyId) ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩)

theorem large (k : Nat) : Deriv n Γ (first k) (.arr (inner k) (pad k (inner k))) :=
  weakenClosed (padFirst _ ((small (Γ := []) (n := 0) k).closed (by simp [Clean])))

theorem contracted (b : Beta (witness k) p u) : Typable 0 u := by
  obtain ⟨rfl,rfl⟩ := (only k).2 b
  have d : Deriv 0 [] (.app (first k) (first k)) _ := .app (large k) (small k)
  exact wrapTypable ⟨[],_,by simp [Clean],d⟩ (by intro ρ; simp [ren,firstRen]) _

end FrontierResearch.Opaque

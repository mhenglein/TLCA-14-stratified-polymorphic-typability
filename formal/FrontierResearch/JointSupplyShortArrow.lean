import FrontierResearch.JointSupplyShortKeep

namespace FrontierResearch.JointSupply.Short
open Term Ty Shell

def chain : List Ty → Ty → Ty
  | [], a => a
  | b::ds, a => .arr b (chain ds a)

def arrow (ds : List Ty) (a : Ty) := Ty.arr (chain ds a) a

def general (ds : List Ty) (x : Nat) := Ty.all ((arrow ds (.atom x)).close x 0)

theorem chainClosed (c : Clean (.scope 0) ds) (u : Closed a) : Closed (chain ds a) := by
  induction ds with
  | nil => exact u
  | cons _ _ ih =>
    obtain ⟨h,k⟩ := List.forall_mem_cons.mp c
    exact ⟨h,ih k⟩

theorem chainOpen (c : Clean (.scope 0) ds) (f : Clean (.fresh x) ds) (a : Ty) :
    openAt a 0 ((chain ds (.atom x)).close x 0) = chain ds a ∧
    depth x (chain ds (.atom x)) = ds.length+1 := by
  induction ds with
  | nil => simp [chain,close,openAt,depth]
  | cons _ _ ih =>
    obtain ⟨h,k⟩ := List.forall_mem_cons.mp c
    obtain ⟨z,t⟩ := List.forall_mem_cons.mp f
    rw [chain,chain,close,noClose z,openAt,(unchanged h).1,depth,depthFresh z]
    simp [ih k t,forkCost]

theorem Inputs.finish (h : Inputs n Γ rs ds) (c : Clean (.scope 0) Γ)
    (v : Deriv n (b::Γ) u (chain ds a)) : Deriv n (b::Γ) (run u (rs.map Term.shift)) a := by
  induction h generalizing u with
  | nil => exact v
  | cons w _ ih => exact ih (.app v (w.shift c))

theorem Inputs.supplier (h : Inputs n Γ rs ds) (c : Clean (.scope 0) Γ)
    (f : Clean (.fresh x) Γ) : Deriv n Γ (supply rs) (general ds x) := by
  have cl := chainClosed (h.closed c) (a := .atom x) True.intro
  exact .gen f (.lam cl (h.finish c (.var rfl)))

theorem instantiate (l : ds.length+2 ≤ n) (c : Clean (.scope 0) ds) (f : Clean (.fresh x) ds)
    (w : Deriv n Γ t (general ds x)) (u : Closed a) : Deriv n Γ t (arrow ds a) := by
  have v : Closed (arrow ds (.atom x)) := ⟨chainClosed c True.intro,True.intro⟩
  obtain ⟨e,p⟩ := chainOpen c f a
  have b : ((arrow ds (.atom x)).close x 0).level 0 ≤ n := by
    rw [levelClose v,arrow,depth,p]
    simpa [depth,forkCost] using l
  simpa only [arrow,close,if_true,openAt,e] using Deriv.inst w b u

theorem delayInput (h : Clean (.scope 0) ds) (c : Clean (.scope 0) Γ)
    (v : Deriv n Γ t a) : Deriv n Γ (hold ds.length t) (chain ds a) := by
  induction ds with
  | nil => exact v
  | cons _ _ ih =>
    obtain ⟨u,z⟩ := List.forall_mem_cons.mp h
    exact .lam u ((ih z).shift c)

end FrontierResearch.JointSupply.Short

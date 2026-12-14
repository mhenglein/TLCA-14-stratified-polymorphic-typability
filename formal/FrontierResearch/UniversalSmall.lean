import FrontierResearch.UniversalBuild

namespace FrontierResearch.Universal
open Ty Term ManyCalls Difference Hide Switch

/-- λp q c. q h h (p v I I). The input c is discarded. -/
def active (h v : Term) :=
  Term.app (send (.var 0) h.shift.shift h.shift.shift)
    (trail 2 (.app (.var 1) v.shift.shift))

def low (h v : Term) := Term.lam (.lam (active h v).discard)

def pick (a : Ty) := Ty.arr a (.arr a a)

def input (a b : Ty) :=
  Ty.arr (.arr a (pad 2 a)) (.arr (pick (.arr a b)) (waitFor 1 b))

theorem smallEntry (c : Clean (.scope 0) Γ)
    (f : Deriv n Γ h (.arr a b)) (w : Deriv n Γ v a) :
    Deriv n Γ (low h v) (input a b) := by
  have cx := f.closed c
  have cp := (padFirst (n := n) 2 cx.1).closed (by simp [Clean])
  have cq : Closed (pick (.arr a b)) := ⟨cx,cx,cx⟩
  have c₁ := List.forall_mem_cons.mpr ⟨cp,c⟩
  have c₂ := List.forall_mem_cons.mpr ⟨cq,c₁⟩
  let Δ := pick (.arr a b) :: .arr a (pad 2 a) :: Γ
  have l : Deriv n Δ h.shift.shift (.arr a b) := (f.shift c).shift c₁
  have q : Deriv n Δ (.var 0) (pick (.arr a b)) := .var rfl
  have p : Deriv n Δ (.var 1) (.arr a (pad 2 a)) := .var rfl
  have r := Used.along 2 (.app p ((w.shift c).shift c₁))
  have d : Deriv n Δ (active h v) b := .app (.app (.app q l) l) r
  exact .lam cp (.lam cq (d.discard c₂))

theorem buildLow (pos : 2 ≤ n) (ok : Joint n h g v) :
    Joint n receiver g (fun e => low h (v e)) := by
  obtain ⟨Γ,a,b,c,f,w⟩ := ok
  have cx := f.closed c
  have cp := (padFirst (n := n) 2 cx.1).closed (by simp [Clean])
  have cq : Closed (pick (.arr a b)) := ⟨cx,cx,cx⟩
  have ct : Closed (input a b) := ⟨cp,cq,waitClosed 1 cx.2⟩
  have r : Deriv n (input a b :: Γ) (.app (.var 0) (first 2))
      (.arr (pick (.arr a b)) (waitFor 1 b)) :=
    .app (.var rfl) (weakenClosed (padFirst 2 cx.1))
  have l := Deriv.app r (leftType cx cx)
  have u := Deriv.app r (rightType cx cx)
  have p := skipCall (r := 0) (b := b) l pos cx.2 (waitClosed 1 cx.2)
  exact ⟨Γ,_,b,c,.lam ct (.app p u),fun e he => smallEntry c f (w e he)⟩

end FrontierResearch.Universal

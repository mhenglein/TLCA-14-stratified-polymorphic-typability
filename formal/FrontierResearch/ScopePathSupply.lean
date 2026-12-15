import FrontierResearch.ScopePathRun

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

def extra (k : Nat) (a : Ty) := Shell.arrows polyId k a
def projection (s : Nat) (a : Ty) := Ty.arr a (waitFor s a)

theorem clearEnv : Clean (.scope 0) [] := by simp [Clean]

theorem feedIds (k : Nat) (h : Deriv n Γ u (extra k a)) :
    Deriv n Γ (trail k u) a := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih => exact ih (.app h (weakenClosed (identityType n)))

theorem makerType (pos : 2 ≤ n) (s k : Nat) (cl : Closed a) :
    Deriv n [] (maker s k) (.arr (projection s a) (extra k (diag a))) := by
  have b := (monoFirst (n := n) s clearEnv cl).closed clearEnv
  refine .lam b (typeHold k ?_ (List.forall_mem_cons.mpr ⟨b,clearEnv⟩)
    ((identityType n).closed clearEnv))
  exact .lam cl (trailType pos s cl (.app (.var rfl) (.var rfl)))

/-- Generalize only after the function has consumed all its arguments. -/
theorem innerType (pos : 2 ≤ n) (s k : Nat) :
    Deriv n [] (trail k (.app (maker s k) (first s))) polyId := by
  have cl : Closed (.atom 0) := True.intro
  apply Deriv.gen (x := 0) (a := diag (.atom 0)) (by simp [Clean])
  exact feedIds k (.app (makerType pos s k cl) (monoFirst s clearEnv cl))

theorem receiverType (pos : 2 ≤ n) (r : Nat) (cl : Closed y)
    (u : Deriv n [] (payload t) a)
    (l : Deriv n [y] (.var 0) (diag Hide.port))
    (h : Deriv n [y] (.var 0) (diag a)) :
    Deriv n [] (receiver r t) (.arr y (extra r answer)) := by
  have left := Deriv.app l (weakenClosed (dummyType n))
  have mid := Deriv.app left (weakenClosed (identityType n))
  have right := Deriv.app h (weakenClosed u)
  have z := skipCall (r := 0) mid pos (b := answer) ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
    (u.closed clearEnv)
  exact .lam cl (typeHold r (.app z right) (List.forall_mem_cons.mpr ⟨cl,clearEnv⟩)
    ((identityType n).closed clearEnv))

theorem freeReceiver (pos : 2 ≤ n) (r : Nat) (t : Term) :
    Deriv n [] (receiver r t) (.arr polyId (extra r answer)) := by
  obtain ⟨Γ,a,_,d⟩ := monotone (n := 1) (m := n) (by omega) (payloadForm t).2.2
  have u : Deriv n [] (payload t) a := by
    simpa using cutEnv d (k := 0) ((scopedIff _).mp (payloadForm t).1)
  have v : Deriv n [polyId] (.var 0) (selector 0) := .var rfl
  exact receiverType pos r ((identityType n).closed clearEnv) u
    (startCall v pos ((dummyType n).closed clearEnv)) (startCall v pos (u.closed clearEnv))

theorem fixedReceiver (pos : 2 ≤ n) (r : Nat) (ok : Typable n t) :
    Deriv n [] (receiver r t) (.arr (diag Hide.port) (extra r answer)) := by
  have cl := (dummyType n).closed clearEnv
  exact receiverType pos r ⟨cl,cl⟩ (payloadType pos ok) (.var rfl) (.var rfl)

end FrontierResearch.ScopePath

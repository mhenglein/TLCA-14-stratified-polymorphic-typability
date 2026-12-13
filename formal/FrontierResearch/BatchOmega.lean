import FrontierResearch.BatchChecks
import FrontierResearch.Maximal

namespace FrontierResearch.Batch.Omega
open Ty

abbrev Truth := Nat → Prop

def extend (p : Prop) (v : Truth) : Truth
  | 0 => p
  | k+1 => v k

def putAt (v : Truth) (i : Nat) (p : Prop) : Truth := fun j => if i = j then p else v j

/-- This test is only for a variable and D. It is not a model of
arbitrary application. -/
def test (σ v : Truth) : Ty → Prop
  | .atom i => σ i
  | .ref i => v i
  | .arr a _ => ¬test σ v a
  | .all b => ∀ p, test σ (extend p v) b

theorem independent {v w : Truth} (h : a.ok (.scope d)) (e : ∀ j, j < d → v j = w j) :
    test σ v a = test σ w a := by
  induction a generalizing d v w with
  | atom => rfl
  | ref => exact e _ h
  | arr _ _ l _ => exact congrArg Not (l h.1 e)
  | all _ ih =>
    simp only [test]
    apply congrArg (fun f : Prop → Prop => ∀ p, f p)
    funext p
    apply ih (d := d+1) h
    rintro (_|j) u
    · rfl
    · exact e j (Nat.lt_of_succ_lt_succ u)

theorem closed (h : Closed a) : test σ v a = test σ w a :=
  independent (d := 0) h fun _ e => (Nat.not_lt_zero _ e).elim

theorem introKey (a : Ty) :
    test σ v (a.close i d) = test (putAt σ i (v d)) v a := by
  induction a generalizing d v with
  | atom => simp only [close]; split <;> simp_all [test,putAt]
  | ref => rfl
  | arr _ _ l _ => exact congrArg Not l
  | all _ ih =>
    simp only [test]
    apply congrArg (fun f : Prop → Prop => ∀ p, f p)
    funext p
    exact ih (v := extend p v) (d := d+1)

theorem instantiate (a : Ty) (c : Closed u) :
    test σ v (openAt u d a) = test σ (putAt v d (test σ v u)) a := by
  induction a generalizing d v with
  | atom => rfl
  | ref => simp only [openAt]; split <;> simp_all [test,putAt]
  | arr _ _ l _ => exact congrArg Not l
  | all _ ih =>
    simp only [test]
    apply congrArg (fun f : Prop → Prop => ∀ p, f p)
    funext p
    rw [ih (v := extend p v),closed (v := extend p v) (w := v) c]
    have e : putAt (extend p v) (d+1) (test σ v u) = extend p (putAt v d (test σ v u)) := by
      funext j
      cases j <;> simp [extend,putAt]
    rw [e]

theorem specialise (h : ∀ w, test σ w (.all b)) (c : Closed u) :
    test σ v (openAt u 0 b) := by
  have e : putAt v 0 (test σ v u) = extend (test σ v u) (fun i => v (i+1)) := by
    funext j
    cases j <;> simp [extend,putAt]
  rw [instantiate _ c,e]
  exact h _ _

theorem useVar (d : Deriv n Γ (.var i) a) (e : Γ[i]? = some b) (c : Closed b)
    (h : test σ v b) : test σ v a := by
  generalize t : Term.var i = u at d
  induction d generalizing v σ with
  | var l => cases t; rw [e] at l; cases l; exact h
  | lam | app => cases t
  | gen f _ ih =>
    intro p
    rw [introKey]
    refine ih e ?_ t
    rw [← introKey (d := 0),noClose (f b (List.mem_of_getElem? e)),closed (w := v) c]
    exact h
  | inst _ _ cu ih =>
    exact specialise (fun _ => ih e (by rw [closed (w := v) c]; exact h) t) cu

theorem useDup (d : Deriv n Γ dup a) : test σ v a := by
  generalize t : dup = u at d
  induction d generalizing v σ with
  | var | app => cases t
  | lam c b _ =>
    cases t
    obtain ⟨_,_,f,x⟩ := appParts b
    intro h
    exact useVar f rfl c h (useVar x rfl c h)
  | gen _ _ ih => intro p; rw [introKey]; exact ih t
  | inst _ _ cu ih => exact specialise (fun _ => ih t) cu

theorem cannotType (n : Nat) : ¬Typable n (.app dup dup) := by
  rintro ⟨_,_,_,d⟩
  obtain ⟨_,_,f,x⟩ := appParts d
  exact useDup (v := fun _ => True) (σ := fun _ => True) f (useDup x)

theorem erased (n : Nat) :
    Diverges (.app dup dup) ∧ ¬Accept n (.app ident.discard (.app dup dup)) :=
  ⟨divergentControl,fun d => cannotType n d.sound.argument⟩

end FrontierResearch.Batch.Omega

import FrontierResearch.UniversalPair

namespace FrontierResearch.Universal
open Ty Term ManyCalls Difference Hide

def offer (a b t : Ty) := Ty.arr (.arr a (.arr b t)) t
def scheme (a b : Ty) := Ty.all (offer a b (.ref 0))

theorem package (c : Clean (.scope 0) Γ) (x : Deriv n Γ h a) (y : Deriv n Γ v b) :
    Deriv n Γ (pair h v) (scheme a b) := by
  obtain ⟨i,fr⟩ := pickFresh (a :: b :: Γ)
  obtain ⟨fa,f⟩ := List.forall_mem_cons.mp fr
  obtain ⟨fb,f⟩ := List.forall_mem_cons.mp f
  have g : Closed (.arr a (.arr b (.atom i))) := ⟨x.closed c,y.closed c,True.intro⟩
  have q : Deriv n Γ (pair h v) (offer a b (.atom i)) :=
    .lam g (.app (.app (.var rfl) (x.shift c)) (y.shift c))
  have d := Deriv.gen f q
  simpa only [scheme,offer,close,noClose fa,noClose fb,if_true] using d

theorem openPackage (pos : 4 ≤ n) (d : Deriv n Γ t (scheme a b))
    (ca : Closed a) (cb : Closed b) (cx : Closed x) : Deriv n Γ t (offer a b x) := by
  obtain ⟨ea,la⟩ := unchanged ca (u := x)
  obtain ⟨eb,lb⟩ := unchanged cb (u := x)
  have cost : (offer a b (.ref 0)).level 0 ≤ n := by
    simp only [offer,level,la,lb,if_true]
    exact pos
  simpa only [offer,openAt,if_true,ea,eb] using Deriv.inst d cost cx

theorem leftType (ca : Closed a) (cb : Closed b) :
    Deriv n Γ (first 1) (.arr a (.arr b a)) := .lam ca (.lam cb (.var rfl))

theorem rightType (ca : Closed a) (cb : Closed b) :
    Deriv n Γ last (.arr a (.arr b b)) := .lam ca (.lam cb (.var rfl))

theorem buildHigh (pos : 4 ≤ n) (ok : Joint n h g v) :
    Joint n receiver g (fun e => high h (v e)) := by
  obtain ⟨Γ,a,b,c,f,t⟩ := ok
  let x := Ty.arr a b
  have cx : Closed x := f.closed c
  have ca : Closed a := cx.1
  have cs : Closed (scheme x a) := by
    have u := weaken cx (Nat.zero_le 1)
    exact ⟨⟨u,u.1,Nat.zero_lt_one⟩,Nat.zero_lt_one⟩
  let z := Ty.arr (selector 2) (scheme x a)
  have cz : Closed z := ⟨selectorClosed _,cs⟩
  have r : Deriv n (z :: Γ) (.app (.var 0) (first 2)) (scheme x a) :=
    .app (.var rfl) (weakenClosed (projectionType 2 n))
  have l := Deriv.app (openPackage pos r cx ca cx) (leftType cx ca)
  have u := Deriv.app (openPackage pos r cx ca ca) (rightType cx ca)
  refine ⟨Γ,z,b,c,.lam cz (.app l u),?_⟩
  intro e mem
  exact .lam (selectorClosed 2) ((package c f (t e mem)).shift c)

end FrontierResearch.Universal

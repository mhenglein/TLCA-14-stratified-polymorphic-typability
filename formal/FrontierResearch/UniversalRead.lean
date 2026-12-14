import FrontierResearch.UniversalBind

namespace FrontierResearch.Universal
open Ty Term ManyCalls Difference Hide Switch

abbrev pack (v : Term) := v.shift.shift.shift
abbrev head (h : Term) := send (.var 1) (pack h) (pack h)
abbrev arg (v : Term) := trail 2 (.app (.var 2) (pack v))

theorem unpack (v : Term) : (pack v).subst fill = v := by
  unfold pack shift
  rw [renComp,renComp]
  exact undoRen v (fun _ => rfl)

theorem align (c : Clean (.scope 0) Δ) (key : Δ[2]? = some p) (l : Locked n p)
    (u : Deriv n Δ (arg v) a) (x : Deriv n Δ (arg w) b) :
    Deriv n Δ (arg w) a := by
  obtain ⟨_,_,f,_⟩ := appParts x
  obtain ⟨_,_,g,_⟩ := appParts f
  obtain ⟨_,_,z,y⟩ := appParts g
  have t : Deriv n Δ (pack w) p.input := by
    rw [← sameInput z c key l]
    exact y
  apply changeHead 2 u
  intro _ d
  refine Column.changeApp d (fun _ r => r) ?_
  intro _ _ op _
  apply Deriv.app op
  rw [← sameInput op c key l] at t
  exact t

theorem readLow (pos : 1 ≤ n) (le : n ≤ 3) (mem : i ∈ g)
    (ok : Joint n receiver g (fun e => low h (v e))) : Joint n h g v := by
  obtain ⟨Γ,t,_,c,d,u⟩ := ok
  obtain ⟨_,p⟩ := normalize d c
  obtain ⟨_,body⟩ := Relay.bodyAt p
  have y := pruneClean (n := n) c
  have ct := (p.forget.closed y).1
  have clean := List.forall_mem_cons.mpr ⟨ct,y⟩
  obtain ⟨_,_,_,_,outer,_,_,_⟩ := body.decompose
  cases outer with
  | app fn other =>
    have ca := other.forget.closed clean
    obtain ⟨a,b,s,q,w⟩ := expose y ct fn
    have l := (firstLocked s clean le).2
    have cp := List.forall_mem_cons.mpr ⟨s.closed clean,y⟩
    have cq := List.forall_mem_cons.mpr ⟨q.closed clean,cp⟩
    have cz := List.forall_mem_cons.mpr ⟨ca,cq⟩
    have entry e he := w (normalize (u e he) c).choose_spec
    obtain ⟨_,_,f,r⟩ := appParts (entry i mem)
    have a := plug pos y ct ca s q f
    change Deriv _ _ ((head h).subst fill) _ at a
    simp only [head,send,subst,unpack] at a
    have j : Joint n (send (first 1) h h) g (fun e => trail 2 (.app (first 2) (v e))) := by
      refine ⟨_,_,_,leavesClean _,a,?_⟩
      intro e he
      obtain ⟨_,_,_,arg'⟩ := appParts (entry e he)
      have fixed := align (v := v i) (w := v e) cz rfl l r arg'
      have out := plug pos y ct ca s q fixed
      rw [arg,trailSub,subst,subst,unpack] at out
      exact out
    exact moveHead (chooseFirst ..) (unwrap 2 j)

end FrontierResearch.Universal

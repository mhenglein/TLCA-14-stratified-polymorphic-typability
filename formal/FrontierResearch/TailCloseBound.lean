import FrontierResearch.TailCloseBands

namespace FrontierResearch.TailClose
open Span TailDemand

def Potential (n m B : Nat) (rs : List Rule) (h : Nat → Nat) :=
  ∀ r ∈ rs, (r.kind = .input → Reach n m B rs r.high 0) →
    h r.high = h r.low + r.gap

theorem heights (u : Inside k N rs) (q : Span.Quiet (active n m B N rs)) :
    ∃ h, (∀ i, k+1 ≤ h i) ∧ Potential n m B rs h := by
  obtain ⟨a,g,v,_⟩ := lengths q k 0
  let h (i : Nat) := if l : i < N then a ⟨i,l⟩ else k+1
  refine ⟨h,fun i => ?_,?_⟩
  · unfold h
    split
    · exact g _
    · exact Nat.le_refl _
  · intro r y z
    obtain ⟨p,s,_⟩ := u r y
    simp only [h,dif_pos s,dif_pos p]
    exact v _ _ _ ⟨r,y,z,rfl,rfl,rfl⟩

/-- Even when the graph has a bad cycle, only finitely many
different positions can be required. -/
theorem finite (u : Inside k N rs) (l : m ≤ N) (p : Reach n m B rs i d) :
    i < N ∧ d ≤ B+(k+1) := by
  cases p with
  | seed g => exact ⟨by omega,Nat.zero_le _⟩
  | up y _ _ e _ =>
    obtain ⟨_,t,g⟩ := u _ y
    exact ⟨t,by omega⟩
  | down y _ _ e _ => exact ⟨(u _ y).1,by omega⟩

theorem crossed (u : Inside k N rs) (l : m ≤ N) (g0 : ∀ i, k+1 ≤ h i) (v : Potential n m B rs h)
    (p : Reach n m B rs i d) :
    ∃ a, k+1 ≤ a ∧ h i = a+d ∧ Bands k N h a d := by
  induction p with
  | @seed i g =>
    exact ⟨h i,g0 i,rfl,fun b x => ⟨i,by omega,by omega,by omega,fun _ => rfl⟩⟩
  | up y z _ _ _ _ ih =>
    obtain ⟨a,g',e,r⟩ := ih
    obtain ⟨_,t,g⟩ := u _ y
    have w := v _ y z
    exact ⟨a,g',by omega,r.extend g t (by omega)⟩
  | down y z _ _ _ _ ih =>
    obtain ⟨a,g',e,r⟩ := ih
    have w := v _ y z
    exact ⟨a,g',by omega,fun b x => r b (by omega)⟩

end FrontierResearch.TailClose

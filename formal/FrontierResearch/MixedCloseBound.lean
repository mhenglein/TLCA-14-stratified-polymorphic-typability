import FrontierResearch.MixedCloseRange

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

structure Potential (x : Input) (h : Nat → Nat) : Prop where
  room : ∀ i, maximum x.s x.m+1 ≤ h i
  eq : ∀ r k, Active x r k → h r.high = h r.low + gap r k

theorem heights (u : TailClose.Inside 0 N x.rs) (q : Span.Quiet (graph x N)) :
    ∃ h, Potential x h := by
  obtain ⟨a,g,v,_⟩ := lengths q (maximum x.s x.m) 0
  let h (i : Nat) := if l : i < N then a ⟨i,l⟩ else maximum x.s x.m+1
  refine ⟨h,fun i => ?_,?_⟩
  · unfold h
    split
    · exact g _
    · exact Nat.le_refl _
  · intro r k y
    obtain ⟨p,s,_⟩ := u r y.1
    simp only [h,dif_pos s,dif_pos p]
    exact v _ _ _ ⟨r,k,y,rfl,rfl,rfl⟩

theorem crossed (u : TailClose.Inside 0 N x.rs) (l : x.m ≤ N)
    (v : Potential x h) (p : Mark x i d j) :
    ∃ a, maximum x.s x.m+1 ≤ a ∧ h i = a+d ∧ Bands (maximum x.s x.m) N h a d := by
  induction p with
  | @seed i g =>
    exact ⟨h i,v.room i,rfl,fun b _ => ⟨i,by omega,by omega,by omega,fun _ => rfl⟩⟩
  | up y z _ _ _ _ ih =>
    obtain ⟨a,g,e,r⟩ := ih
    have w := v.eq _ _ ⟨y,z⟩
    exact ⟨a,g,by omega,r.extend (Active.gapBound u ⟨y,z⟩) (u _ y).2.1 (by omega)⟩
  | down y z _ _ _ _ ih =>
    obtain ⟨a,g,e,r⟩ := ih
    have w := v.eq _ _ ⟨y,z⟩
    exact ⟨a,g,by omega,fun b x => r b (by omega)⟩

theorem bounded (u : TailClose.Inside 0 N x.rs) (l : x.m ≤ N)
    (q : Span.Quiet (graph x N)) (p : Mark x i d j) :
    d ≤ limit (maximum x.s x.m) N := by
  obtain ⟨h,v⟩ := heights u q
  obtain ⟨_,_,_,z⟩ := crossed u l v p
  exact z.bound

end FrontierResearch.MixedClose

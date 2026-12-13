import FrontierResearch.ContactRead

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

theorem meetingBack (cv : Scoped v) (size : Size n ks)
    (di : srcs.Nodup) (dj : js.Nodup)
    (fi : srcs.map f = ks) (gj : js.map g = ks)
    (pi : apart srcs ks) (pj : apart js ks)
    (w : Valid n v (meeting ks srcs js f g a b c d s)) :
    Valid n (v ∘ up) s ∧
    read (v ∘ up) (call srcs a b) = read (v ∘ up) (call js c d) := by
  simp only [meeting,validAppend,validTwin,validCarriers,validGuard,validMove] at w
  obtain ⟨⟨⟨⟨l,r⟩,t⟩,p⟩,z⟩ := w
  have a1 := reindex (a := .arr (v (up a)) (v (up b))) ⟨cv _,cv _⟩ di size.1 fi pi
    (callFresh fun i m => ⟨p i m _ (by simp),p i m _ (by simp)⟩) t
  have a2 := reindex (a := .arr (v (up c)) (v (up d))) ⟨cv _,cv _⟩ dj size.1 gj pj
    (callFresh fun i m => ⟨p i m _ (by simp),p i m _ (by simp)⟩) t
  rw [l] at a1
  rw [r] at a2
  exact ⟨z,a1.symm.trans a2⟩

theorem sendingBack (cv : Scoped v) (size : Size n ks)
    (w : Valid n v (sending n ks js x y s)) :
    Valid n (v ∘ up) (transmit js x y :: s) := by
  simp only [sending,validCons,validAppend,validTwin,validGuard,validMove,Holds,read] at w
  obtain ⟨e,b,⟨⟨z,p⟩,h⟩,tail⟩ := w
  refine validCons.mpr ⟨?_,tail⟩
  rw [Holds,Function.comp_apply,Function.comp_apply,e,b,← z,sub]
  intro Γ t fr dx
  apply sharedBack dx (cv _) (cv _) size.1 _ _ (fun _ _ => cv _) fr
  · exact fun i m => ⟨p i m _ (by simp),p i m _ (by simp)⟩
  · exact fun i m j u => Nat.eq_zero_of_le_zero (h j u _ (List.mem_map_of_mem m))

theorem copyingBack (sep : apart ks srcs) (w : Valid n v (copying ks srcs r x y s)) :
    Valid n (v ∘ up) (replay srcs x r y :: s) := by
  simp only [copying,validCons,validAppend,validTwin,validGuard,validMove,Holds,read] at w
  obtain ⟨e,b,⟨z,p⟩,tail⟩ := w
  refine validCons.mpr ⟨?_,tail⟩
  have fr : ∀ j ∈ srcs, Away ks ((v ∘ up ∘ r) j) :=
    fun _ m _ u => Nat.eq_zero_of_le_zero (p _ u _ (List.mem_map_of_mem m))
  rw [Holds,Function.comp_apply,Function.comp_apply,e,b]
  exact (passUnder _ sep fr).trans (congrArg (pack ks) z)

theorem Answer.back (pos : 1 ≤ n) (size : Size n ks) (ch : Challenge u m s)
    (r : Answer n ks u m s t f) (c : Scoped v) (h : Valid n v t) :
    Valid n (v ∘ f) (m :: s) := by
  cases r with
  | meet di dj fi gj pi pj =>
    cases ch with
    | clash p _ =>
      obtain ⟨tail,eq⟩ := meetingBack c size di dj fi gj pi pj h
      exact validCons.mpr ⟨(tail _ p).trans eq,tail⟩
  | absorb =>
    cases ch with
    | send p =>
      rw [Function.comp_id]
      refine validCons.mpr ⟨?_,h⟩
      rw [Holds,show _ = anyReply from h _ p]
      exact anyTransfer pos (c _)
  | pass ne =>
    obtain ⟨a,t⟩ := validCons.mp h
    cases ch with
    | send p =>
      rw [Function.comp_id]
      refine validCons.mpr ⟨?_,t⟩
      simp only [Holds,read] at a
      rw [Holds,a,show _ = Ty.atom _ from t _ p]
      exact fun _ _ _ d => d
  | release m =>
    obtain ⟨a,t⟩ := validCons.mp h
    cases ch with
    | send p =>
      rw [Function.comp_id]
      refine validCons.mpr ⟨?_,t⟩
      simp only [Holds,read] at a
      rw [Holds,a,show _ = Ty.atom _ from t _ p]
      exact releaseToken m
  | serve => exact sendingBack c size h
  | intercept _ i =>
    simp only [validCons,Holds,read,tableNil,subId] at h
    obtain ⟨a,e,l⟩ := h
    rw [Function.comp_id]
    refine validCons.mpr ⟨?_,l⟩
    rw [Holds,a,sub,table,if_pos i,e]; rfl
  | echo _ ne =>
    simp only [validCons,Holds,read] at h
    obtain ⟨a,e,l⟩ := h
    rw [Function.comp_id]
    refine validCons.mpr ⟨?_,l⟩
    rw [Holds,a,e,sub,table,if_neg ne]
  | stars =>
    simp only [validCons,Holds,read] at h
    obtain ⟨a,e,l⟩ := h
    rw [Function.comp_id]
    refine validCons.mpr ⟨?_,l⟩
    rw [Holds,a,e]; rfl
  | calls _ sep => exact copyingBack sep h

end FrontierResearch.Contact

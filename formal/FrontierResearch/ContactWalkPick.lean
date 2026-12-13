import FrontierResearch.ContactChoice

/-! A fixed scheduler. Run pending jobs in list order, then take the first
contact, in board order. Only the selected remainder is used. -/
namespace FrontierResearch.Contact.Walk
open Msg Reply

deriving instance DecidableEq for Reply
deriving instance DecidableEq for Signal

def posts (s : Board) (x : Nat) : List Reply :=
  s.filterMap fun
    | post y u => if x = y then some u else none
    | _ => none

theorem posted : u ∈ posts s x ↔ post x u ∈ s := by
  rw [posts,List.mem_filterMap]
  constructor
  · rintro ⟨m,h,e⟩
    cases m <;> simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact h
  · exact fun m => ⟨_,m,by simp⟩

def onAir (s : Board) (x : Nat) := !(posts s x).isEmpty

theorem active : onAir s x = true ↔ Active s x := by
  simp [onAir,Active,← posted]
  cases posts s x <;> simp

/-- The chosen member is removed once. Other copies keep their positions. -/
def splits : List α → List (α × List α)
  | [] => []
  | x :: xs => (x,xs) :: (splits xs).map fun (y,ys) => (y,x :: ys)

theorem removed {xs : List α} (h : (x,t) ∈ splits xs) : xs.Perm (x :: t) := by
  induction xs generalizing t with
  | nil => simp [splits] at h
  | cons y ys ih =>
    simp only [splits,List.mem_cons,Prod.mk.injEq,List.mem_map] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨⟨u,v⟩,m,e⟩
    · exact .refl _
    obtain ⟨rfl,rfl⟩ := e
    exact (List.Perm.cons _ (ih m)).trans (.swap _ _ _)

theorem offeredAt {xs : List α} (h : x ∈ xs) : ∃ t, (x,t) ∈ splits xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨_,List.mem_cons_self⟩
    obtain ⟨t,e⟩ := ih m
    exact ⟨y :: t,List.mem_cons_of_mem _ (List.mem_map_of_mem
      (f := fun (z,w) => (z,y :: w)) e)⟩

def triggers (s : Board) : Msg → List (Option Reply)
  | post x u => ((posts s x).filter fun w => decide (w ≠ u)).map some
  | transmit _ x _ => (posts s x).map some
  | replay _ x _ y => if onAir s x || onAir s y then [none] else []
  | probe .. => []

theorem triggered : u ∈ triggers s m ↔ Challenge u m s := by
  constructor
  · cases m <;> simp [triggers,posted,active] <;> intro h
    · rintro p n rfl
      exact .clash p n
    · rintro p rfl
      exact .send p
    · rintro rfl
      exact .copy h
  · intro h
    cases h with
    | clash p n => exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨posted.mpr p,decide_eq_true n⟩,rfl⟩
    | send p => exact List.mem_map_of_mem (posted.mpr p)
    | copy h => simp [triggers,active,h]

abbrev Event := Msg × Board × Option Reply

def events (s : Board) : List Event :=
  (splits s).flatMap fun (m,t) => (triggers t m).map fun u => (m,t,u)

theorem event : (m,t,u) ∈ events s ↔ (m,t) ∈ splits s ∧ Challenge u m t := by
  simp [events,triggered]
  constructor
  · rintro ⟨a,b,z,w,k,rfl,rfl,rfl⟩
    exact ⟨z,k⟩
  · exact fun h => ⟨_,_,h.1,_,h.2,rfl,rfl,rfl⟩

def pick (s : Board) := (events s).head?

theorem selected (h : pick s = some (m,t,u)) : s.Perm (m :: t) ∧ Challenge u m t := by
  obtain ⟨_,p⟩ := List.head?_eq_some_iff.mp h
  have a := event.mp (show (m,t,u) ∈ events s by rw [p]; exact List.mem_cons_self)
  exact ⟨removed a.1,a.2⟩

theorem silent (h : pick s = none) (e : s.Perm (m :: t)) (c : Challenge u m t) : False := by
  obtain ⟨b,p⟩ := offeredAt (e.mem_iff.mpr List.mem_cons_self)
  have k := (e.symm.trans (removed p)).cons_inv
  have a : Challenge u m b := by
    cases c with
    | clash v w => exact .clash (k.mem_iff.mp v) w
    | send v => exact .send (k.mem_iff.mp v)
    | copy a =>
      apply Challenge.copy
      simpa only [Active,k.mem_iff] using a
  have l := event.mpr ⟨p,a⟩
  rw [List.head?_eq_none_iff.mp h] at l
  contradiction

end FrontierResearch.Contact.Walk

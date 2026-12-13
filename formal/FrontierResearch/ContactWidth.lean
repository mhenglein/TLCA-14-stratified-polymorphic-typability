import FrontierResearch.ContactLocalRun

namespace FrontierResearch.Contact.Local
open Msg Reply Walk Trial

def msgWidth (n : Nat) : Msg → Prop
  | post _ (call ks _ _) | transmit ks _ _ | replay ks _ _ _ =>
      ks.length ≤ blockLimit n
  | _ => True

/-- Every tagged message in a local position carries a bounded key vector. -/
def Width (n : Nat) (x : Tagged) : Prop := ∀ a ∈ x, msgWidth n a.1

def BoardWidth (n : Nat) (s : Board) : Prop := ∀ m ∈ s, msgWidth n m

theorem width_cons (h : msgWidth n m) (q : BoardWidth n s) :
    BoardWidth n (m :: s) := by
  intro u e
  rcases List.mem_cons.mp e with rfl | e
  · exact h
  · exact q _ e

theorem width_append (p : BoardWidth n s) (q : BoardWidth n t) :
    BoardWidth n (s ++ t) := by
  intro m e
  rcases List.mem_append.mp e with e | e
  · exact p _ e
  · exact q _ e

theorem width_move (m : Msg) : msgWidth n (move m) ↔ msgWidth n m := by
  cases m <;> simp only [move, msgWidth]
  all_goals try {cases ‹Reply› <;> rfl}

theorem width_mapMove (h : BoardWidth n s) : BoardWidth n (s.map move) := by
  intro m e
  obtain ⟨u,hu,hmu⟩ := List.mem_map.mp e
  subst m
  exact (width_move u).mpr (h _ hu)

theorem width_guard (ks xs : List Nat) : BoardWidth n (guard ks d xs) := by
  intro m e
  simp only [guard] at e
  obtain ⟨k,hk,e⟩ := List.mem_flatMap.mp e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
  trivial

theorem width_twin (ks : List Nat) (r : Nat → Nat) (a b c d : Nat)
    (h : ks.length ≤ blockLimit n) :
    BoardWidth n (twin ks r a b c d) := by
  intro m e
  simp only [twin, List.mem_cons] at e
  rcases e with rfl | rfl | e
  · exact h
  · exact h
  · contradiction

theorem width_carriers (ks : List Nat) : BoardWidth n (carriers ks) := by
  intro m e
  simp only [carriers] at e
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
  trivial

theorem width_protect (js e : List Nat) (h : BoardWidth n s) :
    BoardWidth n (protect js e s) := by
  exact width_append (width_guard _ _) (width_mapMove h)

theorem width_meeting (ks srcs js : List Nat) (f g : Nat → Nat)
    (a b c d : Nat) (s : Board)
    (_kb : ks.length ≤ blockLimit n)
    (ib : srcs.length ≤ blockLimit n) (jb : js.length ≤ blockLimit n)
    (h : BoardWidth n s) :
    BoardWidth n (meeting ks srcs js f g a b c d s) := by
  simp only [meeting, List.append_assoc]
  exact width_append (width_twin srcs (cell ∘ f) (up a) (up b) 0 1 ib)
    (width_append (width_twin js (cell ∘ g) (up c) (up d) 0 1 jb)
      (width_append (width_carriers ks)
        (width_append (width_guard ks [up a,up b,up c,up d]) (width_mapMove h))))

theorem width_sending (n : Nat) (ks js : List Nat) (x y : Nat) (s : Board)
    (kb : ks.length ≤ blockLimit n) (jb : js.length ≤ blockLimit n)
    (h : BoardWidth n s) :
    BoardWidth n (sending n ks js x y s) := by
  simp only [sending, List.append_assoc]
  apply width_cons (by simpa [msgWidth] using kb)
  apply width_cons (by simpa [msgWidth] using jb)
  exact width_append (width_twin ks cell 0 1 2 3 kb)
    (width_append (width_guard ks [0,1])
      (width_append (width_guard ks (ks.map cell)) (width_mapMove h)))

theorem width_copying (ks srcs : List Nat) (r : Nat → Nat) (x y : Nat) (s : Board)
    (kb : ks.length ≤ blockLimit n) (ib : srcs.length ≤ blockLimit n)
    (h : BoardWidth n s) :
    BoardWidth n (copying ks srcs r x y s) := by
  simp only [copying, List.append_assoc]
  apply width_cons (by simpa [msgWidth] using kb)
  apply width_cons (by simpa [msgWidth] using kb)
  exact width_append (width_twin srcs (up ∘ r) 0 1 2 3 ib)
    (width_append (width_guard ks (srcs.map (up ∘ r))) (width_mapMove h))

theorem width_early (n : Nat) (s : Board) :
    (early n s).length ≤ blockLimit n := by
  simpa [early] using Nat.le_of_eq (lotSize n (base s)).2

theorem width_late (n : Nat) (s : Board) :
    (late n s).length ≤ blockLimit n := by
  simpa [late] using Nat.le_of_eq (lotSize n (base s + blockLimit n)).2

theorem width_step (je : js.length ≤ blockLimit n) (ke : ks.length ≤ blockLimit n)
    (old : BoardWidth n s) (e : Step js ks j q s r b) : BoardWidth n b := by
  cases e with
  | var h => exact width_cons (by simpa [msgWidth] using je) (width_protect _ _ old)
  | lambda => exact width_cons (by simpa [msgWidth] using je) (width_protect _ _ old)
  | beta => exact width_cons (by simpa [msgWidth] using je) (width_protect _ _ old)
  | apply =>
    apply width_cons (by simpa [msgWidth] using ke)
    apply width_cons (by simpa [msgWidth] using je)
    exact width_append (width_guard ks [0,1]) (width_protect js _ old)

theorem prepareWidth (a : prepare n k q s = some b) (old : BoardWidth n s) :
    BoardWidth n b := by
  induction k generalizing q s with
  | zero =>
    cases q with
    | nil => cases a; exact old
    | cons j q => simp [prepare] at a
  | succ k ih =>
    cases q with
    | nil => cases a; exact old
    | cons j q =>
      rw [prepare] at a
      cases h : enter (early n s) (late n s) q s j with
      | none => simp [h] at a
      | some p =>
        simp [h] at a
        obtain ⟨r,c⟩ := p
        apply ih a
        apply width_step (width_early _ _) (width_late _ _) old
        exact entered.mp h

theorem widthErase (h : Width n x) : BoardWidth n (erase x) := by
  intro m e
  obtain ⟨⟨u,d⟩,he,rfl⟩ := List.mem_map.mp e
  exact h _ he

theorem widthTag (h : BoardWidth n s) : Width n (tag d s) := by
  intro a e
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp e
  exact h _ hm

theorem labelWidth (h : BoardWidth n b) (e : label d t b = some y) : Width n y := by
  intro a ha
  have er := labelErase e
  have m : a.1 ∈ erase y := List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [er] at m
  exact h _ m

theorem answerWidth (hm : msgWidth n m) (old : BoardWidth n (erase t))
    (kb : ks.length ≤ blockLimit n)
    (a : Answer n ks u m (erase t) b f) : BoardWidth n b := by
  cases a with
  | @meet srcs js a b x c d s _ _ e1 e2 _ _ =>
    have ib : srcs.length ≤ blockLimit n := by
      have l := congrArg List.length e1
      exact Nat.le_trans (Nat.le_of_eq (by simpa using l)) kb
    have jb : js.length ≤ blockLimit n := by
      have l := congrArg List.length e2
      exact Nat.le_trans (Nat.le_of_eq (by simpa using l)) kb
    exact width_meeting (n := n) (ks := ks) (srcs := srcs) (js := js)
      (f := wire srcs ks) (g := wire js ks) (a := a) (b := b) (c := c) (d := d)
      (s := erase t) kb ib jb old
  | absorb => exact old
  | pass => exact width_cons (by trivial) old
  | release => exact width_cons (by trivial) old
  | @serve srcs a b js x y s =>
    have jb : js.length ≤ blockLimit n := by simpa [msgWidth] using hm
    exact width_sending (n := n) (ks := ks) (js := js) (x := x) (y := y)
      (s := erase t) kb jb old
  | @intercept s x i srcs r y _ _ =>
    apply width_cons (n := n) (m := post x (token i))
    · trivial
    apply width_cons (n := n) (m := replay [] y id (r i))
    · simp [msgWidth]
    · exact old
  | @echo s x y i srcs r _ _ =>
    apply width_cons (n := n) (m := post x (token i))
    · trivial
    apply width_cons (n := n) (m := post y (token i))
    · trivial
    · exact old
  | @stars s x y srcs r _ =>
    apply width_cons (n := n) (m := post x star)
    · trivial
    apply width_cons (n := n) (m := post y star)
    · trivial
    · exact old
  | @calls s x y srcs r _ _ =>
    have ib : srcs.length ≤ blockLimit n := by simpa [msgWidth] using hm
    exact width_copying (n := n) (ks := ks) (srcs := srcs) (r := r) (x := x) (y := y)
      (s := erase t) kb ib old

theorem offerLength (p : Prop) [Decidable p] (s : Board) :
    (offer p s).length ≤ 1 := by
  unfold offer
  split <;> simp

theorem ordinaryLength (ks srcs : List Nat) (s : Board) (x y : Nat)
    (r : Nat → Nat) (k : Signal) :
    (ordinary ks srcs s x y r k).length ≤ 1 := by
  cases k <;> simp only [ordinary] <;> unfold offer <;> split <;> simp

theorem interceptsLength (s : Board) (x y : Nat) (r : Nat → Nat) (i : Nat) :
    (intercepts s x y r i).length ≤ 1 := by
  unfold intercepts offer
  split <;> simp

theorem interceptsFlatLength (srcs : List Nat) (s : Board) (x y : Nat)
    (r : Nat → Nat) :
    (srcs.flatMap (intercepts s x y r)).length ≤ srcs.length := by
  induction srcs with
  | nil => simp
  | cons i srcs ih =>
    rw [List.flatMap_cons, List.length_append]
    have hi := interceptsLength s x y r i
    simpa [Nat.add_comm] using Nat.add_le_add hi ih

theorem copiesLength (ks srcs : List Nat) (s : Board) (x y : Nat) (r : Nat → Nat)
    (h : srcs.length ≤ blockLimit n) :
    (copies ks srcs s x y r).length ≤ blockLimit n + 1 := by
  unfold copies
  dsimp
  have hi := interceptsFlatLength srcs s x y r
  have hf : (srcs.flatMap (intercepts s x y r)).length ≤ blockLimit n :=
    Nat.le_trans hi h
  cases e : posts s x ++ posts s y with
  | nil =>
      simp only [List.length_nil, List.length_append, Nat.zero_add]
      omega
  | cons u us =>
      rw [List.length_append]
      change (ordinary ks srcs s x y r (signal u)).length +
        (srcs.flatMap (intercepts s x y r)).length ≤ blockLimit n + 1
      have hp := ordinaryLength ks srcs s x y r (signal u)
      omega

theorem actionsLength (hm : msgWidth n m) :
    (actions n ks s m u).length ≤ blockLimit n + 1 := by
  cases m with
  | post x q =>
    cases q with
    | call js a b =>
      cases u with
      | none => simp [actions]
      | some v =>
        cases v <;> simp [actions, offer] <;> split <;> simp
    | token i | star => cases u <;> simp [actions]
  | probe i d x => cases u <;> simp [actions]
  | transmit js x y =>
    cases u with
    | none => simp [actions]
    | some v => cases v <;> simp [actions]
  | replay srcs x r y =>
    cases u with
    | none =>
      have hs : srcs.length ≤ blockLimit n := by simpa [msgWidth] using hm
      simpa [actions] using (copiesLength (n := n) ks srcs s x y r hs)
    | some v => simp [actions]

theorem nextWidth (h : Width n x) (e : next n x = some ys) :
    ys.length ≤ blockLimit n + 1 ∧ ∀ y ∈ ys, Width n y := by
  unfold next at e
  cases q : find [] x with
  | none =>
    simp only [q] at e
    split at e
    · contradiction
    · cases e
      exact ⟨by simp, by simp⟩
  | some event =>
    rw [q] at e
    cases e
    rcases event with ⟨⟨m,d⟩,t,u⟩
    have perm : x.Perm ((m,d) :: t) := finds q
    have hm : msgWidth n m := h _ (perm.mem_iff.mpr (List.mem_cons_self))
    have old : BoardWidth n (erase t) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact h _ (perm.mem_iff.mpr (List.mem_cons_of_mem _ hp))
    have kb : (early n (erase x)).length ≤ blockLimit n := width_early _ _
    have al := actionsLength (n := n) (ks := early n (erase x)) (s := erase t)
      (m := m) (u := u) hm
    have len : (replies n x ((m,d),t,u)).length ≤ blockLimit n + 1 := by
      apply Nat.le_trans (List.length_filterMap_le (label d t)
        (actions n (early n (erase x)) (erase t) m u))
      simpa [replies] using al
    constructor
    · exact len
    · intro y hy
      obtain ⟨r,f,ans,lab'⟩ := allowed q hy
      exact labelWidth (answerWidth hm old kb ans) lab'

theorem launchWidth (a : launch n t = some s) : Width n (start n s) := by
  unfold launch at a
  have bs : BoardWidth n s := prepareWidth a (by simp [BoardWidth])
  simpa [start] using widthTag bs

theorem nextWidthTwo (h : Width 2 x) (e : next 2 x = some ys) :
    ys.length ≤ 3 ∧ ∀ y ∈ ys, Width 2 y := by
  simpa [blockLimit] using (nextWidth (n := 2) h e)

end FrontierResearch.Contact.Local

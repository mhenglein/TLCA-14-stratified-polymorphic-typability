import FrontierResearch.ContactWalkSafe

/-! A safe finite board passes its own inspection budget.  The bound is one
more than the board length: every recursive call consumes a distinct source
post, while a path cannot return to an earlier source under accessibility. -/
namespace FrontierResearch.Contact.Walk
open Msg Reply

theorem splitMem {α : Type} (a : α) : ∀ {xs : List α}, a ∈ xs →
    ∃ l r, xs = l ++ a :: r := by
  intro xs h
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], xs, by simp⟩
    · obtain ⟨l,r,e⟩ := ih h
      exact ⟨x :: l,r,by simp [e]⟩

theorem postsCut {s : Board} (e : s = l ++ post x u :: r) (hxy : y ≠ x) :
    posts s y = posts (l ++ r) y := by
  rw [e]
  simp [posts, hxy, List.filterMap_append]

theorem accessibleSub {α : Type} {r q : α → α → Prop}
    (sub : ∀ {a b}, q a b → r a b) {x} (h : Acc r x) : Acc q x := by
  induction h with
  | intro x _ ih =>
    exact .intro x (fun y e => ih y (sub e))

theorem noSelf {α : Type} {r : α → α → Prop} {x : α} (h : Acc r x) : ¬ r x x := by
  induction h with
  | intro x _ ih =>
    intro e
    exact ih x e e

/-! Removing a post at `x` does not alter a bounded path rooted at a
different node, provided that path is known to lead to `x` only through its
final edge.  The transitive path prevents the recursion from reintroducing
the removed source. -/
theorem cutEnds {s : Board} {l r : List Msg} {x : Nat} {u : Reply}
    (e : s = l ++ post x u :: r) {y : Nat} (root : Acc (Next s) x)
    (cur : Acc (Next s) y) (path : Relation.TransGen (Next s) y x)
    : ∀ k, ends (l ++ r) k y = true → ends s k y = true := by
  intro k
  induction k generalizing y with
  | zero => simp [ends] at *
  | succ k ih =>
    intro h
    have yne : y ≠ x := by
      intro z
      subst y
      exact noSelf root.transGen path
    rw [ends] at h
    rw [ends, postsCut e yne]
    apply List.all_eq_true.mpr
    intro q qmem
    have qmemS : q ∈ posts s y := by
      rw [postsCut e yne]
      exact qmem
    have qh := List.all_eq_true.mp h q qmem
    cases q with
    | star | token => rfl
    | call ks a b =>
      have pa : Next s a y := .left (posted.mp qmemS)
      have pb : Next s b y := .right (posted.mp qmemS)
      have patha := Relation.TransGen.trans (.single pa) path
      have pathb := Relation.TransGen.trans (.single pb) path
      have ha := cur.inv pa
      have hb := cur.inv pb
      apply Bool.and_eq_true_iff.mpr
      exact ⟨ih ha patha (Bool.and_eq_true_iff.mp qh).1,
        ih hb pathb (Bool.and_eq_true_iff.mp qh).2⟩

/-! The induction removes an arbitrary member of the board, so the proof
uses a strong induction on its length rather than structural list induction. -/
theorem endsBound : ∀ n (s : Board), s.length = n → ∀ x, Acc (Next s) x →
    ends s (s.length + 1) x = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs x hx
    by_cases active : ∃ u, post x u ∈ s
    · obtain ⟨u, pu⟩ := active
      obtain ⟨l,r,e⟩ := splitMem (post x u) pu
      let t : Board := l ++ r
      have hst : s.length = t.length + 1 := by
        rw [e]
        simp [t, Nat.add_assoc, Nat.add_left_comm]
      have hlt : t.length < n := by omega
      have tsub : ∀ {a b}, Next t a b → Next s a b := by
        intro a b z
        cases z with
        | left p =>
          change _ ∈ l ++ r at p
          apply Next.left
          rw [e]
          rcases List.mem_append.mp p with p | p
          · exact List.mem_append.mpr (Or.inl p)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr p)))
        | right p =>
          change _ ∈ l ++ r at p
          apply Next.right
          rw [e]
          rcases List.mem_append.mp p with p | p
          · exact List.mem_append.mpr (Or.inl p)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr p)))
      rw [ends, List.all_eq_true]
      intro q qmem
      cases q with
      | star | token => rfl
      | call ks a b =>
        have qmemS : post x (call ks a b) ∈ s := posted.mp qmem
        have pa : Next s a x := .left qmemS
        have pb : Next s b x := .right qmemS
        have haS := hx.inv pa
        have hbS := hx.inv pb
        have haT := accessibleSub tsub haS
        have hbT := accessibleSub tsub hbS
        have eaT := ih t.length hlt t (by rfl) a haT
        have ebT := ih t.length hlt t (by rfl) b hbT
        have eaS := cutEnds (s := s) (l := l) (r := r) e hx haS
          (.single pa) (t.length + 1) eaT
        have ebS := cutEnds (s := s) (l := l) (r := r) e hx hbS
          (.single pb) (t.length + 1) ebT
        rw [← hst] at eaS ebS
        exact Bool.and_eq_true_iff.mpr ⟨eaS, ebS⟩
    · have no : posts s x = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro q qmem
        exact active ⟨q, posted.mp qmem⟩
      rw [ends, no]
      rfl

theorem inspectExact (s : Board) : ready s (s.length + 1) = true ↔ Safe s := by
  constructor
  · exact readySafe
  · intro h
    have paths : ∀ x, ends s (s.length + 1) x = true := by
      intro x
      exact endsBound s.length s rfl x (h.stops x)
    apply List.all_eq_true.mpr
    intro m hm
    cases m with
    | post x u => exact paths x
    | probe i d x => exact enoughProbe (paths x) (h.probes hm)
    | transmit | replay => rfl

end FrontierResearch.Contact.Walk

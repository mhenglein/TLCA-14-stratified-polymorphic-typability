import FrontierResearch.ContactWalkPick

/-! Both safety tests are total. The step budget also bounds how far
we follow a call. Failure at one budget says nothing about larger ones. -/
namespace FrontierResearch.Contact.Walk
open Msg Reply

def ends (s : Board) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, x => (posts s x).all fun
    | call _ a b => ends s k a && ends s k b
    | _ => true

def hides (s : Board) (i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, d, x => (posts s x).all fun
    | call js a b => decide (i ∈ js) || (hides s i k (d-1) a && hides s i k (d-1) b)
    | token j => decide (i ≠ j ∨ d ≠ 0)
    | star => true

def test (s : Board) (k : Nat) : Msg → Bool
  | post x _ => ends s k x
  | probe i d x => hides s i k d x
  | _ => true

def ready (s : Board) (k : Nat) := s.all (test s k)

theorem finitePath (h : ends s k x = true) : Acc (Next s) x := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    rw [ends,List.all_eq_true] at h
    constructor
    intro y m
    apply ih
    cases m with
    | left p => exact (Bool.and_eq_true_iff.mp (h _ (posted.mpr p))).1
    | right p => exact (Bool.and_eq_true_iff.mp (h _ (posted.mpr p))).2

theorem hidden (h : hides s i k d x = true) : ¬Leak s i d x := by
  induction k generalizing d x with
  | zero => contradiction
  | succ k ih =>
    rw [hides,List.all_eq_true] at h
    intro l
    cases l with
    | hit m =>
      have := h _ (posted.mpr m)
      simp at this
    | left p ne l | right p ne l =>
      have u := h _ (posted.mpr p)
      simp [ne] at u
      first | exact ih u.1 l | exact ih u.2 l

theorem readySafe (h : ready s k = true) : Safe s := by
  have f := List.all_eq_true.mp h
  constructor
  · intro x
    by_cases a : Active s x
    · obtain ⟨_,p⟩ := a
      exact finitePath (f _ p)
    constructor
    intro y m
    cases m with
    | left p | right p => exact (a ⟨_,p⟩).elim
  · exact fun m => hidden (f _ m)

/-- A common lower bound for a finite family of eventual successes. -/
theorem gather {P : α → Nat → Prop} (xs : List α)
    (f : ∀ x ∈ xs, ∃ k, ∀ l ≥ k, P x l) : ∃ k, ∀ l ≥ k, ∀ x ∈ xs, P x l := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨k,h⟩ := f a List.mem_cons_self
    obtain ⟨j,u⟩ := ih fun _ m => f _ (List.mem_cons_of_mem _ m)
    refine ⟨max k j,fun l e x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | p
    · exact h l (by omega)
    · exact u l (by omega) x p

theorem enoughPath (h : Acc (Next s) x) : ∃ k, ∀ l ≥ k, ends s l x = true := by
  induction h with
  | intro x _ ih =>
    let ok (u : Reply) (l : Nat) := match u with
      | call _ a b => ends s l a && ends s l b
      | _ => true
    have f : ∀ u ∈ posts s x, ∃ k, ∀ l ≥ k, ok u l = true := by
      intro u m
      cases u with
      | star | token => exact ⟨0,fun _ _ => rfl⟩
      | call _ a b =>
        obtain ⟨p,g⟩ := ih a (.left (posted.mp m))
        obtain ⟨q,r⟩ := ih b (.right (posted.mp m))
        exact ⟨max p q,fun l e => Bool.and_eq_true_iff.mpr ⟨g l (by omega),r l (by omega)⟩⟩
    obtain ⟨k,v⟩ := gather (P := fun u l => ok u l = true) _ f
    refine ⟨k+1,fun l e => ?_⟩
    cases l with
    | zero => omega
    | succ l => rw [ends,List.all_eq_true]; exact v l (by omega)

theorem enoughProbe (h : ends s k x = true) (g : ¬Leak s i d x) :
    hides s i k d x = true := by
  induction k generalizing d x with
  | zero => contradiction
  | succ k ih =>
    rw [ends,List.all_eq_true] at h
    rw [hides,List.all_eq_true]
    intro u m
    have z := posted.mp m
    cases u with
    | star => rfl
    | token j =>
      apply decide_eq_true
      by_cases p : i = j
      · subst j; exact .inr (by rintro rfl; exact g (.hit z))
      · exact .inl p
    | call js a b =>
      rw [Bool.or_eq_true]
      by_cases p : i ∈ js
      · exact .inl (decide_eq_true p)
      have u := Bool.and_eq_true_iff.mp (h _ m)
      exact .inr (Bool.and_eq_true_iff.mpr
        ⟨ih u.1 (fun e => g (.left z p e)),ih u.2 (fun e => g (.right z p e))⟩)

theorem safeReady (h : Safe s) : ∃ k, ∀ l ≥ k, ready s l = true := by
  have g : ∀ m ∈ s, ∃ k, ∀ l ≥ k, test s l m = true := by
    intro m p
    cases m with
    | post x _ => exact enoughPath (h.stops x)
    | probe _ _ x =>
      obtain ⟨k,a⟩ := enoughPath (h.stops x)
      exact ⟨k,fun l e => enoughProbe (a l e) (h.probes p)⟩
    | _ => exact ⟨0,fun _ _ => rfl⟩
  obtain ⟨k,f⟩ := gather (P := fun m l => test s l m = true) s g
  exact ⟨k,fun l e => List.all_eq_true.mpr (f l e)⟩

end FrontierResearch.Contact.Walk

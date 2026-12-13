import FrontierResearch.FixedPrefix

/-! The same ordered list of keys can accompany every call. Only keys
that occur free are retained when reading the reply in the proof. -/
namespace FrontierResearch.Fixed
open Ty Batch

def Away (xs : List Nat) (a : Ty) := ∀ i ∈ xs, depth i a = 0

def bindKey (i : Nat) (a : Ty) :=
  if depth i a = 0 then a else .all (a.close i 0)

def pack : List Nat → Ty → Ty
  | [], a => a
  | i :: xs, a => bindKey i (pack xs a)

def look (i : Nat) : Ty → Ty
  | .all b => openAt (.atom i) 0 b
  | a => a

def view : List Nat → Ty → Ty
  | [], a => a
  | i :: xs, a => view xs (look i a)

def supply : List Nat → (Nat → Ty) → Ty → Ty
  | [], _, a => a
  | i :: xs, σ, a => supply xs σ (replace i (σ i) a)

theorem depthBind (a : Ty) (ne : x ≠ i) : depth x (bindKey i a) = depth x a := by
  unfold bindKey
  split
  · rfl
  · exact depthClose a ne

theorem depthPack (a : Ty) (ne : x ∉ xs) : depth x (pack xs a) = depth x a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.mem_cons,not_or] at ne
    rw [pack,depthBind _ ne.1,ih ne.2]

theorem packSilent (f : Away xs a) : pack xs a = a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [pack,ih (fun _ h => f _ (List.mem_cons_of_mem _ h)),bindKey,if_pos (f _ List.mem_cons_self)]

theorem packClosed (xs : List Nat) (c : Closed a) : Closed (pack xs a) := by
  induction xs with
  | nil => exact c
  | cons i xs ih =>
    rw [pack,bindKey]
    split
    · exact ih
    · exact scopeClose ih

theorem viewFlat (xs : List Nat) (z : a.leading = 0) : view xs a = a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases a <;> simp_all [view,leading,look]

theorem depthLook (b : Ty) (ne : x ≠ i) :
    depth x (openAt (.atom i) d b) = depth x b := by
  induction b generalizing d with
  | atom => rfl
  | ref j => by_cases e : d = j <;> simp [openAt,depth,e,ne]
  | arr _ _ l r => simp only [openAt,depth,l,r]
  | all _ ih => exact ih (d := d+1)

theorem depthView (a : Ty) (ne : x ∉ xs) : depth x (view xs a) = depth x a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.mem_cons,not_or] at ne
    rw [view,ih _ ne.2]
    cases a with
    | all b => exact depthLook b ne.1
    | _ => rfl

theorem openLength (i : Nat) (a : Ty) : (openAt (.atom i) d a).leading = a.leading := by
  induction a generalizing d with
  | atom | arr => rfl
  | ref j => simp only [openAt]; split <;> rfl
  | all _ ih => simp only [openAt,leading,ih]

theorem viewClosed (xs : List Nat) (c : Closed a) : Closed (view xs a) := by
  induction xs generalizing a with
  | nil => exact c
  | cons i xs ih =>
    apply ih
    cases a with
    | all b => exact scopeOpen c (u := .atom i) True.intro
    | _ => exact c

theorem viewTrim (xs : List Nat) (m : Trim n a) : Trim n (view xs a) := by
  induction xs generalizing a with
  | nil => exact m
  | cons i xs ih =>
    apply ih
    cases a with
    | all b => exact m.2.openAt (u := .atom i) True.intro True.intro
    | _ => exact m

theorem viewFlatEnd (l : a.leading ≤ xs.length) : (view xs a).leading = 0 := by
  induction xs generalizing a with
  | nil => exact Nat.eq_zero_of_le_zero l
  | cons i xs ih =>
    apply ih
    cases a <;> simp_all [look,leading,openLength]

theorem viewAway (f : Away (i :: xs) (.all b)) (ne : i ∉ xs) :
    Away xs (openAt (.atom i) 0 b) := by
  intro j h
  have nj : j ≠ i := by intro e; subst j; contradiction
  rw [depthLook _ nj]
  exact f j (List.mem_cons_of_mem _ h)

theorem openDepth (c : Closed (.all b)) (f : depth i (.all b) = 0) :
    depth i (openAt (.atom i) 0 b) = b.level 0 := by
  have ca := scopeOpen (u := .atom i) (d := 0) c True.intro
  rw [← levelClose ca,closeAfterOpen b (freshOfZero (a := b) (Nat.le_of_eq f))]

/-- Packing and immediately reading in the reverse order. The keys
are supplied by the caller and need not be discovered by search. -/
theorem readView (nd : xs.Nodup) (h : Trim n a) (c : Closed a)
    (f : Away xs a) (l : a.leading ≤ xs.length) : pack xs (view xs a) = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    by_cases z : a.leading = 0
    · rw [viewFlat _ z,packSilent f]
    cases a with
    | all b =>
      have fr := f _ List.mem_cons_self
      have ci : Closed (.atom i) := True.intro
      have t : Trim n (.atom i) := True.intro
      have len : (openAt (.atom i) 0 b).leading ≤ xs.length := by
        rw [openLength]
        exact Nat.le_of_succ_le_succ l
      rw [view,look,pack,ih d (h.2.openAt ci t) (scopeOpen c ci) (viewAway f ne) len]
      rw [bindKey,openDepth c fr,if_neg (Nat.ne_of_gt h.1.1),closeAfterOpen b (freshOfZero (a := b) (Nat.le_of_eq fr))]
    | _ => exact False.elim (z rfl)

theorem viewCost (nd : xs.Nodup) (h : Trim n a) (c : Closed a)
    (f : Away xs a) (i : Nat) (m : i ∈ xs) : depth i (view xs a) ≤ n := by
  induction xs generalizing a with
  | nil => contradiction
  | cons j xs ih =>
    by_cases z : a.leading = 0
    · rw [viewFlat _ z,f _ m]
      exact Nat.zero_le _
    cases a with
    | all b =>
      obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
      rw [view,look]
      rcases List.mem_cons.mp m with rfl | m
      · rw [depthView _ ne,openDepth c (f _ List.mem_cons_self)]
        exact h.1.2
      · have cj : Closed (.atom j) := True.intro
        exact ih d (h.2.openAt cj True.intro) (scopeOpen c cj) (viewAway f ne) m
    | _ => exact False.elim (z rfl)

theorem viewSub (a : Ty) (g : Proper n σ) (fixes : ∀ i ∈ xs, σ i = .atom i)
    (cnt : (a.sub σ).leading = a.leading) :
    view xs (a.sub σ) = (view xs a).sub σ := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    by_cases z : a.leading = 0
    · rw [viewFlat _ (cnt.trans z),viewFlat _ z]
    cases a with
    | all b =>
      rw [view,view,sub,look,look]
      have t := subOpen (u := .atom i) (i := 0) b g
      rw [sub,fixes _ List.mem_cons_self] at t
      rw [← t]
      apply ih _ (fun _ h => fixes _ (List.mem_cons_of_mem _ h))
      rw [t,openLength,openLength]
      exact Nat.succ.inj cnt
    | _ => exact False.elim (z rfl)

theorem supplySame (xs : List Nat) (p : ∀ i ∈ xs, σ i = τ i) :
    supply xs σ a = supply xs τ a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    rw [supply,supply,p i List.mem_cons_self]
    exact ih (fun _ m => p _ (List.mem_cons_of_mem _ m))

theorem supplySilent (f : Away xs a) : supply xs σ a = a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [supply,replaceMiss (Nat.le_of_eq (f i List.mem_cons_self))]
    exact ih (fun _ h => f _ (List.mem_cons_of_mem _ h))

/-- A used parameter's replacement cannot hide a free key. -/
theorem replacementVisible (b : Ty) (hit : 0 < b.level d)
    (no : depth i (openAt u d b) = 0) : depth i u = 0 := by
  induction b generalizing d with
  | atom => simp [level] at hit
  | ref k =>
    by_cases e : d = k
    · simpa [openAt,e] using no
    · simp [level,e] at hit
  | all _ ih => exact ih (d := d+1) hit no
  | arr l r left right =>
    have both := costLe.mp (show forkCost (depth i (openAt u d l)) (depth i (openAt u d r)) ≤ 0 from Nat.le_of_eq no)
    by_cases h : 0 < l.level d
    · exact left h (Nat.eq_zero_of_le_zero both.1)
    · apply right _ (Nat.eq_zero_of_le_zero both.2)
      simp only [level,forkCost] at hit
      split at hit <;> omega

theorem openingsMiss (p : Opens n a b j) (no : depth i b = 0) : depth i a = 0 := by
  induction p with
  | nil => exact no
  | @step u b _ _ _ _ _ _ ih =>
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (depthOpen (u := u) (d := 0) b) (Nat.le_of_eq (ih no)))

/-- Opening and replacing a private input is ordinary substitution
once all the other leading binders have also been exposed. -/
theorem distribute (c : Closed (.all b))
    (cu : Closed u) (mu : Trim n u) (f : depth i (.all b) = 0)
    (ne : i ∉ xs) (l : (openAt u 0 b).leading = b.leading) :
    replace i u (view xs (openAt (.atom i) 0 b)) = view xs (openAt u 0 b) := by
  have ci : Closed (.atom i) := True.intro
  have cb := scopeOpen (u := .atom i) (d := 0) c ci
  have e := betaClose (u := u) (x := i) cb
  rw [closeAfterOpen b (freshOfZero (a := b) (Nat.le_of_eq f))] at e
  unfold replace
  have same : ∀ j ∈ xs, put atom i u j = atom j := by
    intro j m
    exact if_neg (show i ≠ j by intro q; subst j; contradiction)
  rw [← viewSub _ (properAtom.put cu mu) same,← e]
  rw [← e,openLength,l]

end FrontierResearch.Fixed

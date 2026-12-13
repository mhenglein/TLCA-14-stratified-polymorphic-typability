import FrontierResearch.ContactCertTree

namespace FrontierResearch.Contact.Trial

/-- The whole next layer, unless some position accepts right now. -/
def advance (next : α → Option (List α)) : List α → Option (List α)
  | [] => some []
  | x :: xs => do
    let ys ← next x
    let zs ← advance next xs
    return ys ++ zs

inductive Result where
  | yes | no | unknown
  deriving Repr, DecidableEq

/-- A full layer is consumed only once. Empty means exhausted even when
the allowance is exactly used up. A nonempty frontier at zero is open. -/
def explore (next : α → Option (List α)) : Nat → List α → Result
  | _, [] => .no
  | 0, _ :: _ => .unknown
  | d+1, x :: xs => match advance next (x :: xs) with
    | none => .yes
    | some ys => explore next d ys

variable {next : α → Option (List α)}

theorem found (e : advance next xs = none) : ∃ x ∈ xs, next x = none := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases a : next x with
    | none => exact ⟨x,List.mem_cons_self,a⟩
    | some ys =>
      cases b : advance next xs with
      | none =>
        obtain ⟨y,m,r⟩ := ih b
        exact ⟨y,List.mem_cons_of_mem _ m,r⟩
      | some zs => simp [advance,a,b] at e

theorem parts (e : advance next (x :: xs) = some ys) :
    ∃ as, next x = some as ∧ ∃ bs, advance next xs = some bs ∧ as ++ bs = ys := by
  cases a : next x <;> cases b : advance next xs <;> simp [advance,a,b] at e
  exact ⟨_,rfl,_,rfl,e⟩

theorem forward (e : advance next xs = some ys) (m : x ∈ xs) :
    ∃ zs, next x = some zs ∧ zs ⊆ ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons u xs ih =>
    obtain ⟨as,h,bs,g,rfl⟩ := parts e
    rcases List.mem_cons.mp m with rfl|p
    · exact ⟨_,h,List.subset_append_left _ _⟩
    obtain ⟨_,q,l⟩ := ih g p
    exact ⟨_,q,l.trans (List.subset_append_right _ _)⟩

theorem origin (e : advance next xs = some ys) (m : y ∈ ys) :
    ∃ x ∈ xs, ∃ zs, next x = some zs ∧ y ∈ zs := by
  induction xs generalizing ys with
  | nil => cases e; contradiction
  | cons u xs ih =>
    obtain ⟨as,h,bs,g,rfl⟩ := parts e
    rcases List.mem_append.mp m with p|p
    · exact ⟨u,List.mem_cons_self,_,h,p⟩
    obtain ⟨_,r,q⟩ := ih g p
    exact ⟨_,List.mem_cons_of_mem _ r,q⟩

theorem explore_nil (k : Nat) : explore next k [] = .no := by cases k <;> rfl

theorem exploreYes : explore next d xs = .yes ↔ ∃ x ∈ xs, Hit next d x := by
  induction d generalizing xs with
  | zero =>
    constructor
    · cases xs <;> intro h <;> contradiction
    · rintro ⟨_,_,h⟩; cases h
  | succ d ih =>
    cases xs with
    | nil => simp [explore_nil]
    | cons x xs =>
      rw [explore]
      cases e : advance next (x::xs) with
      | none =>
        obtain ⟨u,m,h⟩ := found e
        exact iff_of_true rfl ⟨u,m,.stop h⟩
      | some ys =>
        simp only [ih]
        constructor
        · rintro ⟨y,m,h⟩
          obtain ⟨u,g,_,a,b⟩ := origin e m
          exact ⟨u,g,.step a b h⟩
        · rintro ⟨u,m,h⟩
          obtain ⟨_,a,s⟩ := forward e m
          cases h with
          | stop t => rw [a] at t; contradiction
          | step t b w => rw [a] at t; cases t; exact ⟨_,s b,w⟩

theorem exploreNo : explore next d xs = .no ↔ ∀ x ∈ xs, check next d x = true := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [explore_nil]
    | cons x xs => exact iff_of_false (by intro h; contradiction) fun h => Bool.false_ne_true (h x List.mem_cons_self)
  | succ d ih =>
    cases xs with
    | nil => simp [explore_nil]
    | cons x xs =>
      rw [explore]
      cases e : advance next (x::xs) with
      | none =>
        obtain ⟨u,m,h⟩ := found e
        constructor
        · intro w; contradiction
        · intro w; exact False.elim ((checked (w u m)).excludes (.stop (k := 0) h))
      | some ys =>
        simp only [ih]
        constructor
        · intro h u m
          obtain ⟨_,a,s⟩ := forward e m
          simp only [check,a,List.all_eq_true]
          exact fun y b => h y (s b)
        · intro h y m
          obtain ⟨u,g,_,a,b⟩ := origin e m
          have w := h u g
          simp only [check,a,List.all_eq_true] at w
          exact w y b

end FrontierResearch.Contact.Trial

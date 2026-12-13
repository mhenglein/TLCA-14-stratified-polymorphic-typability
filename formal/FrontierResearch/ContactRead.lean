import FrontierResearch.ContactGame
import FrontierResearch.ContactReserve

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

abbrev Val := Nat → Ty
def anyReply := Ty.all (.ref 0)
def Scoped (v : Val) := ∀ x, Closed (v x)
def read (v : Val) : Reply → Ty
  | call ks a b => pack ks (.arr (v a) (v b))
  | token i => .atom i
  | star => anyReply

def Transfer (n : Nat) (ks : List Nat) (a b : Ty) :=
  ∀ Γ t, (∀ i ∈ ks, Clean (.fresh i) Γ) → Deriv n Γ t a → Deriv n Γ t b

def Holds (n : Nat) (v : Val) : Msg → Prop
  | post x u => v x = read v u
  | probe i d x => depth i (v x) ≤ d
  | transmit ks x y => Transfer n ks (v x) (v y)
  | replay ks x r y => (v x).sub (table ks (v ∘ r)) = v y

def Valid (n : Nat) (v : Val) (s : Board) := ∀ m ∈ s, Holds n v m
def Fits (n : Nat) (s : Board) := ∃ v, Scoped v ∧ Valid n v s

theorem New.take (h : New n P) : ∃ xs, Size n xs ∧ P xs := by
  obtain ⟨k,h⟩ := h
  have s : Size n (List.range' k (blockLimit n)) :=
    ⟨List.nodup_range' 1 (by decide),List.length_range'⟩
  exact ⟨_,s,h _ s (fun i m => (List.mem_range'_1.mp m).1)⟩

theorem anyTransfer (pos : 1 ≤ n) (c : Closed a) : Transfer n ks anyReply a := by
  intro Γ t _ d
  exact Deriv.inst (b := .ref 0) d pos c

theorem releaseToken (m : i ∈ ks) : Transfer n ks (.atom i) anyReply := by
  intro Γ t fr d
  have e := Deriv.gen (fr _ m) d
  simpa [anyReply,close] using e

theorem Valid.perm {n : Nat} {v : Val} {s t : Board} (p : s.Perm t) :
    Valid n v s ↔ Valid n v t := by simp [Valid,p.mem_iff]

theorem validCons : Valid n v (m :: s) ↔ Holds n v m ∧ Valid n v s := by
  simp [Valid]

theorem validAppend : Valid n v (s ++ t) ↔ Valid n v s ∧ Valid n v t := by
  simp only [Valid,List.forall_mem_append]

theorem validMove : Valid n v (s.map move) ↔ Valid n (v ∘ up) s := by
  have go (m : Msg) : Holds n v (move m) ↔ Holds n (v ∘ up) m := by
    cases m with
    | post _ u => cases u <;> rfl
    | _ => rfl
  simp [Valid,go]

theorem validGuard : Valid n v (guard ks d xs) ↔ ∀ i ∈ ks, ∀ x ∈ xs, depth i (v x) ≤ d := by
  simp only [Valid,guard,List.forall_mem_flatMap,List.forall_mem_map,Holds]

theorem validTwin :
    Valid n v (twin ks r a b c d) ↔
    (Ty.arr (v a) (v b)).sub (table ks (v ∘ r)) = .arr (v c) (v d) := by
  simp [Valid,twin,Holds,sub]

theorem validCarriers : Valid n v (carriers ks) ↔ ∀ i ∈ ks, v (cell i) = .atom i := by
  simp [Valid,carriers,Holds,read]

theorem depthIn (m : i ∈ ks) : depth i (pack ks a) = 0 := by
  induction ks with
  | nil => contradiction
  | cons j js ih =>
    rw [pack]
    by_cases e : i = j
    · subst j
      rw [bindKey]
      split
      · assumption
      · exact ownClose _
    · rw [depthBind _ e]
      exact ih ((List.mem_cons.mp m).resolve_left e)

theorem callFresh (h : ∀ i ∈ ks, depth i a ≤ 0 ∧ depth i b ≤ 0) :
    Away ks (.arr a b) := by
  intro i m
  exact Nat.eq_zero_of_le_zero (Batch.costLe.mpr (h _ m))

/-- Read the same joint answer at a fresh set of carrier names. -/
theorem reindex (c : Closed a) (d : xs.Nodup) (nd : ks.Nodup)
    (names : xs.map f = ks) (sep : apart xs ks) (fr : Away ks a)
    (q : ∀ k ∈ ks, v (cell k) = .atom k) :
    pack ks (a.sub (table xs (v ∘ cell ∘ f))) = pack xs a := by
  subst ks
  have eq : table xs (v ∘ cell ∘ f) = table xs (atom ∘ f) := by
    funext i
    by_cases m : i ∈ xs
    · simp only [table,if_pos m,Function.comp_apply]
      exact q _ (List.mem_map_of_mem m)
    · simp [table,m]
  rw [eq,packNames _ _ _ d c nd sep fr]

end FrontierResearch.Contact

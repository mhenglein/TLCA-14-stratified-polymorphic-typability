import FrontierResearch.ContactSound

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

/-- A stronger invariant is used only to build strategies. -/
def Good (n : Nat) (v : Val) : Msg → Prop
  | post x (call ks a b) =>
    Size n ks ∧ Away ks (v x) ∧ view ks (v x) = .arr (v a) (v b)
  | transmit ks x y =>
    Size n ks ∧ Away ks (v y) ∧ Opens n (v x) (view ks (v y)) (v x).leading
  | m => Holds n v m

def Strong (n : Nat) (v : Val) (s : Board) := ∀ m ∈ s, Good n v m

theorem strongCons : Strong n v (m :: s) ↔ Good n v m ∧ Strong n v s := by
  simp [Strong]

theorem strongAppend : Strong n v (s ++ t) ↔ Strong n v s ∧ Strong n v t := by
  simp only [Strong,List.forall_mem_append]

theorem strongMove : Strong n v (s.map move) ↔ Strong n (v ∘ up) s := by
  have go (m : Msg) : Good n v (move m) ↔ Good n (v ∘ up) m := by
    cases m with
    | post _ u => cases u <;> rfl
    | _ => rfl
  simp [Strong,go]

theorem strongGuard : Strong n v (guard ks d xs) ↔ ∀ i ∈ ks, ∀ x ∈ xs, depth i (v x) ≤ d := by
  simp only [Strong,guard,List.forall_mem_flatMap,List.forall_mem_map,Good,Holds]

theorem strongTwin : Strong n v (twin ks r a b c d) ↔
    (Ty.arr (v a) (v b)).sub (table ks (v ∘ r)) = .arr (v c) (v d) := by
  simp [Strong,twin,Good,Holds,sub]

theorem strongCarriers : Strong n v (carriers ks) ↔ ∀ i ∈ ks, v (cell i) = .atom i := by
  simp [Strong,carriers,Good,Holds,read]

theorem Size.enough (l : Size n ks) (t : Trim n a) : a.leading ≤ ks.length := by
  rw [l.2]; exact leadingBound t

theorem Strong.callEq (h : Strong n v s) (c : Proper n v)
    (p : post x (call ks a b) ∈ s) : v x = pack ks (.arr (v a) (v b)) := by
  obtain ⟨l,f,e⟩ := show Size n ks ∧ Away ks (v x) ∧ view ks (v x) = .arr (v a) (v b) from h _ p
  rw [← e,readView l.1 (c x).2 (c x).1 f (l.enough (c x).2)]

/-- Structural weight ignores private names, including vacuous ones. -/
def mass : Ty → Nat
  | .arr A B => 24 * (mass A + mass B)
  | .all A => mass A
  | _ => 1

theorem positive (a : Ty) : 0 < mass a := by
  induction a <;> simp only [mass] <;> omega

theorem massOpen (a : Ty) (d i : Nat) : mass (openAt (.atom i) d a) = mass a := by
  induction a generalizing d with
  | ref => simp only [openAt]; split <;> rfl
  | _ => simp_all [openAt,mass]

theorem massView (ks : List Nat) (a : Ty) : mass (view ks a) = mass a := by
  induction ks generalizing a with
  | nil => rfl
  | cons i js ih =>
    rw [view,ih]
    cases a <;> first | rfl | exact massOpen _ _ _

theorem pairMass (e : view ks a = .arr b c) :
    mass a = 24 * (mass b + mass c) := by rw [← massView ks a,e,mass]

theorem sameLeading (a : Ty) (ne : mass a ≠ 1) (σ : Val) :
    (a.sub σ).leading = a.leading := by
  induction a with
  | all a ih => rw [sub,leading,leading,ih ne]
  | arr => rfl
  | _ => exact (ne rfl).elim

theorem Strong.stops (h : Strong n v s) (x : Nat) : Acc (Next s) x := by
  suffices ∀ d, ∀ x, mass (v x) = d → Acc (Next s) x from this _ x rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro x rfl
    constructor
    intro y e
    apply ih _ _ _ rfl
    cases e with
    | @left _ _ a b p | @right _ _ a b p =>
      have q := h _ p
      simp only [Good] at q
      have := pairMass q.2.2
      have := positive (v y)
      omega

theorem Strong.leak (h : Strong n v s) (c : Proper n v) (q : Leak s i d x) :
    d < depth i (v x) := by
  induction q with
  | hit p =>
    have l := h _ p
    simp only [Good,Holds,read] at l
    simp [l,depth]
  | left p e _ ih | right p e _ ih =>
    rw [h.callEq c p,depthPack _ e,depth]
    exact Nat.lt_of_not_ge fun g => (Nat.not_le.mpr ih) (by
      have := Batch.costLe.mp g; omega)

theorem Strong.safe (h : Strong n v s) (c : Proper n v) : Safe s :=
  ⟨h.stops,fun {i d x} m l => Nat.not_lt.mpr (show depth i (v x) ≤ d from h _ m) (h.leak c l)⟩

end FrontierResearch.Contact

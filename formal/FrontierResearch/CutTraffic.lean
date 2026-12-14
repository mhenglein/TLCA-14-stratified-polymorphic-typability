import FrontierResearch.CutCount

namespace FrontierResearch.Cut

def total (xs : List X) (f : X → Nat) := (xs.map f).sum

theorem addTotal (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem switch (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total,List.map_nil,List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.sum_cons,Nat.zero_add]; exact ih
  | cons x xs ih =>
    have h (g : X → Nat) : total (x :: xs) g = g x + total xs g := rfl
    simp only [h,ih,addTotal]

theorem lower (xs : List X) (f : X → Nat) (h : ∀ x, b ≤ 2 * f x) :
    xs.length * b ≤ 2 * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change (xs.length+1)*b ≤ 2*(f x + total xs f)
    rw [Nat.succ_mul xs.length]
    have := h x
    omega

theorem upper (xs : List X) (f : X → Nat) (h : ∀ x, 2 * f x ≤ b) :
    2 * total xs f ≤ xs.length * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change 2*(f x + total xs f) ≤ (xs.length+1)*b
    rw [Nat.succ_mul xs.length]
    have := h x
    omega

theorem substantial (xs : List X) (f : X → Nat) (nonempty : 0 < xs.length)
    (h : xs.length * b ≤ 2 * total xs f) : ∃ x, b ≤ 2 * f x := by
  apply Classical.byContradiction
  intro bad
  have low x : 2 * f x < b := Nat.lt_of_not_ge (fun le => bad ⟨x,le⟩)
  have hi := upper xs f (b := b-1) (fun x => by have := low x; omega)
  have bp : 0 < b := by
    cases xs with
    | nil => contradiction
    | cons x _ => have := low x; omega
  have z := Nat.mul_lt_mul_of_pos_left (show b-1 < b by omega) nonempty
  omega

def crossings (w : Fin r → List M) := total (List.finRange r) fun i => (w i).length

/-- Each cut may have a different protocol. On one common input every
choice of accepting runs has large combined traffic. -/
theorem many {S : Type} {p t : Fin r → Party (Choice h d) S (Fin q)}
    (pos : 1 ≤ n) (le : n ≤ k+1) (size : 0 < h^d)
    (few : 2 * volume q l ≤ h^d) (ok : ∀ i, Decides n r k (p i) (t i)) :
    ∃ a, ∀ w, (∀ i, Trace (p i) (t i) a a (w i)) → r*l ≤ 2 * crossings w := by
  apply Classical.byContradiction
  intro bad
  have fail (a : Choice h d) : ∃ w, (∀ i, Trace (p i) (t i) a a (w i)) ∧
      2 * crossings w < r*l := by
    apply Classical.byContradiction
    intro none
    exact bad ⟨a,fun w z => Nat.le_of_not_lt (fun e => none ⟨w,z,e⟩)⟩
  let w x := Classical.choose (fail x)
  have runs x i : Trace (p i) (t i) x x (w x i) := (Classical.choose_spec (fail x)).1 i
  obtain ⟨a,inj⟩ := Word.digits h d
  let X := List.finRange (h^d)
  let R := List.finRange r
  let cost i j := (w (a j) i).length
  have h₁ (i : Fin r) : h^d*l ≤ 2 * total X (cost i) :=
    traffic pos le (ok i) few a inj (fun x => w x i) (fun x => runs x i)
  have h₂ := lower R _ h₁
  rw [switch X R (fun j i => cost i j) |>.symm] at h₂
  have ex : X.length * (r*l) ≤ 2 * total X (fun j => crossings (w (a j))) := by
    have same : X.length * (r*l) = R.length * (h^d*l) := by
      simp only [X,R,List.length_finRange,← Nat.mul_assoc,Nat.mul_comm (h^d) r]
    rw [same]
    exact h₂
  obtain ⟨j,z⟩ := substantial X _ (by simpa [X] using size) ex
  exact (Nat.not_lt_of_ge z) (Classical.choose_spec (fail (a j))).2

end FrontierResearch.Cut

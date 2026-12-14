import FrontierResearch.MixedPairLower

namespace FrontierResearch.MixedPair
open Term Ty Span Overlap Word Shell

def needs (j : Nat) (x : Ty) := Ty.arr x (Shell.arrows bottom j x)
def stem (j : Nat) := Shell.arrows bottom j bottom

theorem stemClosed (j) : Closed (stem j) := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact ⟨Nat.zero_lt_one,ih⟩

theorem atStem (pos : 1 ≤ n) (l : a+1 ≤ j) :
    Deriv n [] (first a) (stem j) := by
  suffices ∀ s t i (Γ : List Ty), s ≤ t → Γ[i]? = some bottom →
      Deriv n Γ (delay i s) (stem t) by
    cases j with
    | zero => omega
    | succ j => exact .lam Nat.zero_lt_one (this a j 0 _ (by omega) rfl)
  intro s
  induction s with
  | zero =>
    intro t i Γ _ g
    exact fromLeaf (.var g) pos (stemClosed t)
  | succ s ih =>
    intro t i Γ h g
    cases t with
    | zero => omega
    | succ t => exact .lam Nat.zero_lt_one (ih t (i+1) _ (by omega) g)

def types (c : Nat) (X Y : Ty) : Nat → Ty
  | 0 => needs c X
  | 1 | 2 => X
  | _ => Y

theorem supplied (hx : Deriv n [] (first a) X) (hz : Deriv n [] (first b) X)
    (hy : Deriv n [] (first e) Y) (c) (i) (l : i < 4) :
    Deriv n [] (first (row c a b e i)) (types c X Y i) := by
  match i with
  | 0 => exact typeFirst c bottom Nat.zero_lt_one (hx.closed (by simp [Clean]))
  | 1 => exact hx
  | 2 => exact hz
  | 3 => exact hy
  | _+4 => omega

theorem two {Γ : List Ty} (h : ∀ i, i < 4 → Γ[i+1]? = some (types c X Y i)) :
    ∀ t ∈ pair, ∃ b, Deriv n Γ (t.term 1) b :=
  List.forall_mem_cons.mpr ⟨⟨_,.app (.var (h 0 (by decide))) (.var (h 1 (by decide)))⟩,
    List.forall_mem_cons.mpr ⟨⟨_,.app (.var (h 0 (by decide))) (.var (h 2 (by decide)))⟩,by simp⟩⟩

theorem unused (pos : 1 ≤ n) (c a b e : Nat) :
    Typable n (listTerm (row c a b e) pair) := by
  have hx := atStem (a := a) (j := max a b + 1) pos (by omega)
  have hz := atStem (a := b) (j := max a b + 1) pos (by omega)
  have hy := atStem (a := e) (j := e+1) pos (by omega)
  exact assemble pos (supplied hx hz hy c) (fun _ h => two h)

theorem same (pos : 1 ≤ n) (c a e : Nat) :
    Typable n (listTerm (row c a a e) triple) := by
  have hy := atStem (a := e) (j := e+1) pos (by omega)
  have hx : Deriv n [] (first a) (needs a (stem (e+1))) :=
    typeFirst _ _ Nat.zero_lt_one (stemClosed _)
  apply assemble pos (supplied hx hx hy c)
  intro Γ h
  exact List.forall_mem_cons.mpr
    ⟨⟨_,.app (.var (h 1 (by decide))) (.var (h 3 (by decide)))⟩,two h⟩

end FrontierResearch.MixedPair

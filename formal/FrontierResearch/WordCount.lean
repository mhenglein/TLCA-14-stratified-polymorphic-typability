import FrontierResearch.WordExact

namespace FrontierResearch.Word
open Binding

/-- Generate h^d different sequences. No library of finite cardinalities
is needed. The zero-width cases are handled by the same bound. -/
theorem digits (h d : Nat) : ∃ f : Fin (h^d) → Fin d → Fin h,
    ∀ x y, f x = f y → x = y := by
  induction d with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i,fun x y _ => Fin.ext ?_⟩
    have a := x.isLt
    have b := y.isLt
    simp at a b
    omega
  | succ d ih =>
    rw [Nat.pow_succ]
    by_cases p : h = 0
    · subst h
      simp only [Nat.mul_zero]
      exact ⟨fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
    have hp := Nat.pos_of_ne_zero p
    obtain ⟨f,inj⟩ := ih
    let first (x : Fin (h^d*h)) : Fin h := ⟨x.val % h,Nat.mod_lt _ hp⟩
    let rest (x : Fin (h^d*h)) : Fin (h^d) :=
      ⟨x.val / h,(Nat.div_lt_iff_lt_mul hp).mpr x.isLt⟩
    refine ⟨fun x => Fin.cases (motive := fun _ => Fin h) (first x) (f (rest x)),?_⟩
    intro x y eq
    have e : first x = first y := congrFun eq 0
    have q : rest x = rest y := inj _ _ (funext fun i => congrFun eq i.succ)
    have a : x.val % h = y.val % h := congrArg Fin.val e
    have b : x.val / h = y.val / h := congrArg Fin.val q
    apply Fin.ext
    calc
      x.val = x.val % h + h * (x.val / h) := (Nat.mod_add_div _ _).symm
      _ = y.val := by rw [a,b,Nat.mod_add_div]

/-- A possibly input-dependent summary is allowed to read the entire
binding graph at once. Equal summaries need only imply the comparison
on the given family. -/
theorem capacity (pos : 2 ≤ n) (c : Compatible R) (obs : Determines R n)
    {α : Type} (summarize : (Fin d → Fin h) → α) (available : List α)
    (mem : ∀ f, summarize f ∈ available)
    (same : ∀ f g, summarize f = summarize g → R (showWord f) (showWord g)) :
    h^d ≤ available.length := by
  obtain ⟨f,inj⟩ := digits h d
  have unique : ((List.finRange (h^d)).map (summarize ∘ f)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange (h^d)).imp (fun ne e =>
      ne (inj _ _ (injective pos c obs _ _ (same _ _ e)))))
  have sub : (List.finRange (h^d)).map (summarize ∘ f) ⊆ available := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mem _
  simpa using unique.length_le_of_subset sub

/-- Even the constants and the compressor may depend on the selected
order. The alphabet size alone must be independent of h and d. -/
def Bounded (R : Term → Term → Prop) :=
  ∃ m : Nat, 0 < m ∧ ∀ h d : Nat, ∃ (α : Type) (xs : List α)
    (encode : (Fin d → Fin h) → α), xs.length ≤ m^(h + 2*d + 2) ∧
      (∀ f, encode f ∈ xs) ∧
      (∀ f g, encode f = encode g → R (showWord f) (showWord g))

theorem impossible (pos : 2 ≤ n) (c : Compatible R) (lim : Bounded R) :
    ¬ Determines R n := by
  rintro obs
  obtain ⟨m,p,small⟩ := lim
  let h := m^4 + 2
  have ge : 2 ≤ h := Nat.le_add_left _ _
  obtain ⟨_,xs,encode,w,mem,same⟩ := small h h
  have low := capacity pos c obs encode xs mem same
  have high : m^(h + 2*h + 2) ≤ (m^4)^h := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right p (by omega)
  have bad : (m^4)^h < h^h := Nat.pow_lt_pow_left (by unfold h; omega) (by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans low (Nat.le_trans w high)) bad

end FrontierResearch.Word

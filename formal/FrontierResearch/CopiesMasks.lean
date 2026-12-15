import FrontierResearch.CopiesChainExact

namespace FrontierResearch.Copies
open Ty Term Overlay

/-! s positions, each choosing one of m vertices. Every potential
conflict is a named ordered pair of cells, independent of the mask. -/

abbrev Cell (s m : Nat) := Fin s × Fin m
abbrev Pair (s m : Nat) := Cell s m × Cell s m
abbrev Matrix (m : Nat) := (Fin m × Fin m) → Bool

def cell (i : Fin s) (v : Fin m) : Fin (s*m) :=
  ⟨i.val*m+v.val,by
    have z := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at z
    omega⟩

theorem earlierCell {i j : Fin s} (e : i < j) (v w : Fin m) :
    (cell i v).val < (cell j w).val := by
  have z := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from e)
  rw [Nat.succ_mul] at z
  simp only [cell]
  omega

theorem sameCell (i j : Fin s) (v w : Fin m) :
    cell i v = cell j w ↔ i = j ∧ v = w := by
  constructor
  · intro h
    have a : i = j := by
      rcases Nat.lt_trichotomy i.val j.val with e | e | e
      · have x := earlierCell (i := i) (j := j) e v w
        rw [h] at x
        exact (Nat.lt_irrefl _ x).elim
      · exact Fin.ext e
      · have x := earlierCell (i := j) (j := i) e w v
        rw [h] at x
        exact (Nat.lt_irrefl _ x).elim
    subst j
    have := congrArg Fin.val h
    simp only [cell] at this
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,rfl⟩; rfl

def groups (s m : Nat) :=
  (List.finRange s).map (fun i => (List.finRange m).map (cell i))

def pairs (xs : List α) (ys : List β) := xs.flatMap (fun x => ys.map (fun y => (x,y)))

def cells (s m : Nat) := pairs (List.finRange s) (List.finRange m)

def conflicts (mask : Pair s m → Bool) :=
  ((pairs (cells s m) (cells s m)).filter mask).map fun (p,q) =>
    (cell p.1 p.2,cell q.1 q.2)

def maskedTerm (n : Nat) (mask : Pair s m → Bool) :=
  hitTerm (n-1) (groups s m) (conflicts mask)

def Clique (s : Nat) (g : Matrix m) :=
  ∃ f : Fin s → Fin m, ∀ i j, i ≠ j → f i ≠ f j ∧ g (f i,f j) = true

/-- Allowed across positions only at distinct, adjacent vertices.
Entries in one position never conflict. -/
def missing (s : Nat) (g : Matrix m) (e : Pair s m) : Bool :=
  if e.1.1 = e.2.1 then false else if e.1.2 = e.2.2 then true else !g (e.1.2,e.2.2)

theorem allCells (p : Cell s m) : p ∈ cells s m := by
  rcases p with ⟨a,b⟩
  simp [cells,pairs]

theorem allPairs (e : Pair s m) : e ∈ pairs (cells s m) (cells s m) := by
  rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [pairs,List.mem_flatMap,List.mem_map,allCells,true_and]
  exact ⟨_,_,rfl⟩

theorem groupHit (S : Fin (s*m) → Prop) :
    (∀ c ∈ groups s m, ∃ i ∈ c, S i) ↔ ∀ i, ∃ v, S (cell i v) := by
  simp only [groups,List.forall_mem_map]
  simp
  constructor
  · intro h i
    obtain ⟨_,⟨r,rfl⟩,e⟩ := h i
    exact ⟨r,e⟩
  · intro h i
    obtain ⟨r,e⟩ := h i
    exact ⟨_,⟨r,rfl⟩,e⟩

theorem avoidMask (S : Fin (s*m) → Prop) (mask : Pair s m → Bool) :
    (∀ e ∈ conflicts mask, S e.1 → ¬ S e.2) ↔
      ∀ i v j w, mask ((i,v),(j,w)) = true → S (cell i v) → ¬ S (cell j w) := by
  simp only [conflicts,List.forall_mem_map,List.mem_filter,allPairs,true_and]
  simp

theorem cliqueHit (s : Nat) (g : Matrix m) :
    IndependentHit (groups s m) (conflicts (missing s g)) ↔ Clique s g := by
  constructor
  · rintro ⟨S,h,f⟩
    have hit := (groupHit S).mp h
    let c (i : Fin s) := (hit i).choose
    refine ⟨c,fun i j ne => ?_⟩
    have a : missing s g ((i,c i),(j,c j)) ≠ true := fun bad =>
      (avoidMask S _).mp f _ _ _ _ bad (hit i).choose_spec (hit j).choose_spec
    by_cases e : c i = c j
    · simp [missing,ne,e] at a
    · exact ⟨e,by simpa [missing,ne,e] using a⟩
  · rintro ⟨c,h⟩
    let S (x : Fin (s*m)) := ∃ i, cell i (c i) = x
    refine ⟨S,(groupHit S).mpr (fun i => ⟨c i,i,rfl⟩),(avoidMask S _).mpr ?_⟩
    intro i v j w mask x y
    simp only [S,sameCell,exists_eq_left] at x y
    subst v w
    by_cases e : i = j
    · simp [missing,e] at mask
    · obtain ⟨d,l⟩ := h i j e
      simp [missing,e,d,l] at mask

theorem maskedExact (n : Nat) (pos : 2 ≤ n) (s : Nat) (g : Matrix m) :
    Typable n (maskedTerm n (missing s g)) ↔ Clique s g := by
  cases n with
  | zero => omega
  | succ k => exact (hitExact pos _ _).trans (cliqueHit s g)

end FrontierResearch.Copies

import FrontierResearch.PairBuild

namespace FrontierResearch.Pair
open Term Difference

/-- First fix the heights of the h choices up to a common translation.
Each further slot names the choice made at one position. -/
def chain (h : Nat) : Graph := (List.range (h-1)).map fun i => (i+1,i)

def edges (a : Fin d → Fin h) : Graph :=
  chain h ++ (List.finRange d).map fun i => (h + i.val,(a i).val)

theorem fits (a : Fin d → Fin h) : Fits (h+d) (edges a) := by
  intro e p
  rcases List.mem_append.mp p with q | q
  · obtain ⟨i,v,rfl⟩ := List.mem_map.mp q
    have := List.mem_range.mp v
    dsimp; omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp q
    dsimp; omega

theorem rank (f : Nat → Nat) (eq : ∀ e ∈ chain h, f e.1 = f e.2 + 1)
    (i : Nat) (v : i < h) : f i = f 0 + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : f (i+1) = f i + 1 :=
      eq _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
    rw [e,ih (by omega),Nat.add_assoc]

theorem agree (a b : Fin d → Fin h) :
    Balanced (edges a ++ edges b) ↔ a = b := by
  constructor
  · rintro ⟨f,p⟩
    have c := rank (h := h) f
      (fun _ z => p _ (List.mem_append_left _ (List.mem_append_left _ z)))
    have pick (w : Fin d → Fin h) (i : Fin d) :
        (h + i.val,(w i).val) ∈ edges w :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    funext i
    have x : f (h+i.val) = f (a i).val + 1 := p _ (List.mem_append_left _ (pick a i))
    have y : f (h+i.val) = f (b i).val + 1 := p _ (List.mem_append_right _ (pick b i))
    rw [c _ (a i).isLt] at x
    rw [c _ (b i).isLt] at y
    apply Fin.ext
    omega
  · rintro rfl
    let f (i : Nat) := if i < h then i else
      if p : i-h < d then (a ⟨i-h,p⟩).val + 1 else 0
    have ok : ∀ e ∈ edges a, f e.1 = f e.2 + 1 := by
      intro e w
      rcases List.mem_append.mp w with r | r
      · obtain ⟨i,t,rfl⟩ := List.mem_map.mp r
        have := List.mem_range.mp t
        simp only [f,if_pos (show i < h by omega),if_pos (show i+1 < h by omega)]
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
        simp [f,i.isLt,(a i).isLt,Nat.not_lt.mpr (Nat.le_add_right h i.val)]
    exact ⟨f,fun e w => ok e (Or.elim (List.mem_append.mp w) id id)⟩

def part (a : Fin d → Fin h) := table (h+d) (edges a)

def compare (k : Nat) (a b : Fin d → Fin h) :=
  test (h+d) k (part a) (part b)

theorem closedPart (a : Fin d → Fin h) : Scoped 0 (part a) ∧ Final (part a) :=
  ManyCalls.tableForm (fits a)

theorem compareIff (pos : 1 ≤ n) (k : Nat) (a b : Fin d → Fin h) :
    Typable n (compare k a b) ↔ k+2 ≤ n ∨ a = b :=
  (exact pos (fits a) (fits b)).trans (or_congr Iff.rfl (agree a b))

theorem equal (pos : 1 ≤ n) (l : n ≤ k+1) (a b : Fin d → Fin h) :
    Typable n (compare k a b) ↔ a = b := by
  rw [compareIff pos,or_iff_right (by omega)]

end FrontierResearch.Pair

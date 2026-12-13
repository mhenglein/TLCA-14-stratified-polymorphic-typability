import FrontierResearch.ParityFamily

namespace FrontierResearch.Parity
open Term Blot

def toggle (w : Word) (i : Nat) : Word := fun j => if i = j then !(w j) else w j

theorem outside (w : Word) (ge : h ≤ i) : odd (toggle w i) h = odd w h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [odd,ih (by omega)]; simp [toggle,show i ≠ h by omega]

theorem invert (w : Word) (lt : i < h) : odd (toggle w i) h = !(odd w h) := by
  induction h with
  | zero => omega
  | succ h ih =>
    simp only [odd]
    by_cases e : i = h
    · subst i
      rw [outside w (Nat.le_refl _)]
      simp only [toggle,↓reduceIte]
      cases w h <;> simp
    · rw [ih (by omega), show toggle w i h = w h by simp [toggle,e]]
      cases w h <;> simp

theorem exactImage (pos : 2 ≤ n) (w : Word) (h : Nat) :
    Typable n (.app (left n h w) (right n)) ↔ odd w h = true := by
  change Typable n (Padding.program (n-1) (input w h)) ↔ _
  rw [Padding.spectrum pos (by omega),or_iff_left (by omega),exactOrder pos]

theorem invisible {ps : List (List Side)} (a : Family d f) (small : ps.length < h) (w : Word) :
    ∃ i, i < h ∧ ∀ p ∈ ps, look p (f w) = look p (f (toggle w i)) := by
  let index := fun p => Classical.choose (a.read p)
  have missing : ∃ i, i < h ∧ i ∉ ps.map index := by
    apply Classical.byContradiction
    intro no
    have sub : List.range h ⊆ ps.map index := by
      intro i m
      exact Classical.byContradiction fun bad => no ⟨i,List.mem_range.mp m,bad⟩
    have u := List.nodup_range.length_le_of_subset sub
    simp only [List.length_range,List.length_map] at u
    omega
  obtain ⟨i,l,m⟩ := missing
  refine ⟨i,l,?_⟩
  intro p b
  have ne : i ≠ index p := fun e => m (List.mem_map.mpr ⟨p,b,e.symm⟩)
  exact Classical.choose_spec (a.read p) w (toggle w i) (by
    change w (index p) = toggle w i (index p)
    simp [toggle,ne])

/-- Every individual explanation of a sound alarm on any erasure of
an even image must force at least one bit per switch. -/
theorem necessary (pos : 2 ≤ n) (ok : Sound n alarm later)
    (lf : Thin 0 (left n h w) f) (rx : Thin 0 (right n) x)
    (cert : Forces alarm f x ps) : h ≤ ps.length := by
  have fail := ok.root f x
  have bad : ¬ Typable n (.app (left n h w) (right n)) :=
    fun t => fail (thin (by omega) t (.app lf rx)) (cert f .same (fun _ _ => rfl))
  have even : odd w h = false := by simpa [exactImage pos] using bad
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨g,b,rfl,m⟩ := (family n h).mirror lf
  obtain ⟨i,u,l⟩ := invisible b short w
  have yes := (exactImage pos (toggle w i) h).mpr (by rw [invert w u,even]; rfl)
  exact ok.root _ _ (thin (by omega) yes (.app (m _) rx)) (cert _ (b.near _ _) l)

/-- No length below h suffices, even if the proof and all intervening
moves are chosen by inspecting both complete operands. -/
theorem noDetection (pos : 2 ≤ n) (ok : Sound n alarm later)
    (a : Local r alarm) (lt : r < h) (w : Word) :
    ¬ Detect n alarm later (.app (left n h w) (right n)) := by
  intro m
  obtain ⟨f,x,l,y,z⟩ := (Padding.rootOnly (n := n) (by omega) ok (n-1) (input w h)).mp m
  obtain ⟨_,b,g⟩ := a f x z
  exact Nat.not_le.mpr lt (Nat.le_trans (necessary pos ok (w := w) (h := h) l y g) b)

theorem empty (h : Nat) : odd (fun _ => false) h = false := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [odd] using ih

theorem miss (pos : 2 ≤ n) (ok : Sound n alarm later) (a : Local r alarm) :
    ∃ t, Scoped 0 t ∧ ¬ Typable n t ∧ ¬ Detect n alarm later t := by
  let w : Word := fun _ => false
  refine ⟨_,(Padding.operands (n-1) (input w (r+1))).1,?_,
    noDetection pos ok a (Nat.lt_succ_self r) w⟩
  change ¬ Typable n (.app (left n (r+1) w) (right n))
  rw [exactImage pos,empty]; decide

/-- A single swap makes this fixed image pass. A second undoes it. -/
theorem controls :
    ¬ Typable 2 (.app (left 2 0 (fun _ => false)) (right 2)) ∧
    Typable 2 (.app (left 2 1 (fun _ => true)) (right 2)) ∧
    ¬ Typable 2 (.app (left 2 2 (fun _ => true)) (right 2)) ∧
    Typable 2 (.app (left 2 2 (fun j => j == 0)) (right 2)) := by
  simp only [exactImage (Nat.le_refl 2)]
  decide

end FrontierResearch.Parity

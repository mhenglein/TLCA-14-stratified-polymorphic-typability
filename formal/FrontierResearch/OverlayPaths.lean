import FrontierResearch.OverlayTree
import FrontierResearch.OverlapCalls

namespace FrontierResearch.Overlay
open Term Ty JointSupply

def Locks (n m : Nat) (Γ : List Ty) :=
  ∀ i, i < m → ∃ a, Γ[i]? = some a ∧ Locked n a

theorem trimInput (m : Trim n p) : Trim n p.input := by
  induction p with
  | atom | ref => trivial
  | all _ ih => exact ih m.2
  | arr => exact m.1

/-- One shared input at every traversed slot. Output choices can vary. -/
theorem slot (c : Ready n Γ) (e : Γ[i]? = some p) (l : Locked n p)
    (d : Deriv n Γ (.app (.var i) t) a) :
    Deriv n Γ t p.input ∧ Trim n p.input ∧
    ∀ u, Deriv n Γ u p.input → Deriv n Γ (.app (.var i) u) a := by
  obtain ⟨b,r,f,x⟩ := appParts d
  have eq : b = p.input := sameInput f c.clean e l
  subst b
  exact ⟨x,trimInput (c.trim p (List.mem_of_getElem? e)),
    fun _ y => Overlap.copyAt .here d c.clean e l y⟩

def useAt (i : Nat) (w : Term) := Term.app (.var i) w

/-- Expand a tree of slot calls into paths, retaining the head at each step. -/
inductive Paths (n m : Nat) : Term → List Term → Prop where
  | one : Paths n m t [t]
  | join : n ≤ k+1 → Paths n m t ts → Paths n m u us →
      Paths n m (gate k t u) (ts ++ us)
  | call : i < m → Paths n m t ts → Paths n m (useAt i t) (ts.map (useAt i))

theorem Paths.inhabited (q : Paths n m t ts) : ∃ u, u ∈ ts := by
  induction q with
  | one => exact ⟨_,List.mem_singleton_self _⟩
  | join _ _ _ h _ =>
    obtain ⟨_,x⟩ := h
    exact ⟨_,List.mem_append_left _ x⟩
  | call _ _ h =>
    obtain ⟨_,x⟩ := h
    exact ⟨_,List.mem_map_of_mem x⟩

theorem Paths.atSlot (pos : 2 ≤ n) (q : Paths n m t ts) (c : Ready n Γ)
    (h : Locks n m Γ) (g : Trim n a) :
    Deriv n Γ t a ↔ ∀ u ∈ ts, Deriv n Γ u a := by
  induction q generalizing a with
  | one => simp
  | join le _ _ x y => rw [gateIff pos le c g,x g,y g,List.forall_mem_append]
  | @call i t ts hi r ih =>
    obtain ⟨p,e,l⟩ := h i hi
    rw [List.forall_mem_map]
    constructor
    · intro d u hu
      obtain ⟨x,b,f⟩ := slot c e l d
      exact f _ ((ih b).mp x _ hu)
    · intro z
      obtain ⟨u,hu⟩ := r.inhabited
      obtain ⟨_,b,f⟩ := slot c e l (z u hu)
      exact f _ ((ih b).mpr (fun v hv => (slot c e l (z v hv)).1))

theorem Paths.calls (pos : 2 ≤ n) (q : Paths n m t ts) (c : Ready n Γ)
    (h : Locks n m Γ) (hi : i < m) :
    (∃ a, Deriv n Γ (useAt i t) a) ↔ Wants n Γ (ts.map (useAt i)) := by
  obtain ⟨p,e,l⟩ := h i hi
  unfold Wants
  rw [List.forall_mem_map]
  constructor
  · rintro ⟨a,d⟩ u hu
    obtain ⟨x,b,f⟩ := slot c e l d
    exact ⟨a,f _ ((q.atSlot pos c h b).mp x _ hu)⟩
  · intro z
    obtain ⟨u,hu⟩ := q.inhabited
    obtain ⟨a,d⟩ := z u hu
    obtain ⟨_,b,f⟩ := slot c e l d
    refine ⟨a,f _ ((q.atSlot pos c h b).mpr ?_)⟩
    intro v hv
    obtain ⟨_,y⟩ := z v hv
    exact (slot c e l y).1

end FrontierResearch.Overlay

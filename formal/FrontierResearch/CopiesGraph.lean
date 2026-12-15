import FrontierResearch.CopiesExact

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- Vertices are numbered 0 to m−1. Edges may be repeated and a loop
excludes every proper colouring. -/
def ThreeColourable (es : List (Fin m × Fin m)) :=
  ∃ c : Fin m → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2

def addr (i : Fin m) (j : Fin 4) : Fin (4*m) := ⟨4*i.val+j.val, by omega⟩

def vertex (i : Fin m) : List (Clause (Fin (4*m))) :=
  let p := addr i
  [.require (p 3) (p 0),.branch (p 3) (p 1) (p 2),
   .exclude (p 0) (p 1),.exclude (p 0) (p 2),.exclude (p 1) (p 2)]

def edge (e : Fin m × Fin m) : List (Clause (Fin (4*m))) :=
  [.exclude (addr e.1 0) (addr e.2 0),.exclude (addr e.1 1) (addr e.2 1),
   .exclude (addr e.1 2) (addr e.2 2)]

def compile (es : List (Fin m × Fin m)) :=
  (List.finRange m).flatMap vertex ++ es.flatMap edge

def graphTerm (n : Nat) (es : List (Fin m × Fin m)) := program (n-1) (compile es)

theorem splitGraph (v : Fin (4*m) → Bool) (es : List (Fin m × Fin m)) :
    Satisfies v (compile es) ↔
    (∀ i, Satisfies v (vertex i)) ∧ ∀ e ∈ es, Satisfies v (edge e) := by
  simp only [Satisfies,compile,List.forall_mem_append,List.forall_mem_flatMap]
  simp

def Selected (v : Fin (4*m) → Bool) (i : Fin m) (j : Fin 3) :=
  v (addr i ⟨j.val, by omega⟩) = true

theorem someSelected {v : Fin (4*m) → Bool} (i : Fin m) (h : Satisfies v (vertex i)) :
    ∃ j, Selected v i j := by
  simp [Satisfies,vertex,Holds] at h
  rcases h.1 with h0 | h0
  · rcases h.2.1 with h1 | h1 | h1
    · simp [h0] at h1
    · exact ⟨1,h1⟩
    · exact ⟨2,h1⟩
  · exact ⟨0,h0⟩

theorem apart {v : Fin (4*m) → Bool} {i j : Fin m}
    (h : Satisfies v (edge (i,j))) {a b}
    (s : Selected v i a) (t : Selected v j b) : a ≠ b := by
  rintro rfl
  simp [Satisfies,edge,Holds] at h
  have f : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases f with rfl | rfl | rfl
  · change v (addr i 0) = true at s
    change v (addr j 0) = true at t
    simp [s,t] at h
  · change v (addr i 1) = true at s
    change v (addr j 1) = true at t
    simp [s,t] at h
  · change v (addr i 2) = true at s
    change v (addr j 2) = true at t
    simp [s,t] at h

theorem toGraph {es : List (Fin m × Fin m)} (h : Satisfies v (compile es)) :
    ThreeColourable es := by
  obtain ⟨u,w⟩ := (splitGraph v es).mp h
  have sel := fun i => someSelected i (u i)
  exact ⟨fun i => (sel i).choose,fun e he =>
    apart (w e he) (sel e.1).choose_spec (sel e.2).choose_spec⟩

/-- The fourth position is the complement of the red flag. -/
def encode (c : Fin m → Fin 3) (u : Fin (4*m)) : Bool :=
  let i : Fin m := ⟨u.val/4, by omega⟩
  if u.val%4 = 3 then decide (c i ≠ 0) else decide ((c i).val = u.val%4)

theorem encodeAddr (c : Fin m → Fin 3) (i : Fin m) (j : Fin 4) :
    encode c (addr i j) =
    if j.val = 3 then decide (c i ≠ 0) else decide ((c i).val = j.val) := by
  have d : (4*i.val+j.val)/4 = i.val := by omega
  have r : (4*i.val+j.val)%4 = j.val := by omega
  simp [encode,addr,d,r]

theorem vertexOK (c : Fin m → Fin 3) (i : Fin m) : Satisfies (encode c) (vertex i) := by
  have t : c i = 0 ∨ c i = 1 ∨ c i = 2 := by omega
  rcases t with e | e | e <;> simp [Satisfies,vertex,Holds,encodeAddr,e] <;> decide

theorem edgeOK (c : Fin m → Fin 3) (e : Fin m × Fin m) (h : c e.1 ≠ c e.2) :
    Satisfies (encode c) (edge e) := by
  simp [Satisfies,edge,Holds,encodeAddr]
  omega

theorem graphFlags (es : List (Fin m × Fin m)) :
    (∃ v, Satisfies v (compile es)) ↔ ThreeColourable es := by
  refine ⟨fun ⟨_,h⟩ => toGraph h,?_⟩
  rintro ⟨c,h⟩
  exact ⟨encode c,(splitGraph _ es).mpr ⟨vertexOK c,fun e he => edgeOK c e (h e he)⟩⟩

/-- Uniform many-one translation for every order at least three. -/
theorem graphExact (n : Nat) (high : 3 ≤ n) (es : List (Fin m × Fin m)) :
    Typable n (graphTerm n es) ↔ ThreeColourable es := by
  cases n with
  | zero => omega
  | succ k => exact (exactClauses high _).trans (graphFlags es)

end FrontierResearch.Copies

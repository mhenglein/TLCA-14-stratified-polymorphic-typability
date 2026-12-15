import FrontierResearch.CopiesChainExact

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- If no group is present, the only tests are compositions. All slots
can use the same monomorphic identity, even at order zero. -/
theorem noGroups (j k : Nat) (es : List (Fin m × Fin m)) :
    Typable j (hitTerm k [] es) := by
  apply assemble (fun _ => .arr bottom bottom) (fun _ _ => .lam clBottom (.var rfl))
  intro Γ _ o env
  simp only [Wants,requests,List.map_nil,List.nil_append,List.forall_mem_map]
  intro e _
  exact ⟨bottom,.app (.var (env e.2)) (.app (.var (env e.1)) (.var o))⟩

/-- One order higher a meet can offer different domains at its two
calls. The predecessor can be returned at its original type throughout. -/
theorem freeChain {cs : List (Fin m)} (c : Clean (.scope 0) Γ)
    (o : Γ[m+d+1]? = some bottom) (env : ∀ i : Fin m, Γ[i.val+d+1]? = some poly)
    (key : Γ[0]? = some v) : Pass (k+1) Γ (chain k d cs) := by
  induction cs generalizing d Γ v with
  | nil =>
    have x : Deriv (k+2) Γ (.var 0) v := .var key
    exact ⟨_,Overlay.split (Nat.le_refl _) c x (.lam clBottom (x.shift c))⟩
  | cons i cs ih =>
    have next := List.forall_mem_cons.mpr ⟨clBottom,c⟩
    have later : ∀ i : Fin m, (bottom::Γ)[i.val+(d+1)+1]? = some poly := by
      intro j
      rw [← Nat.add_assoc]
      exact env j
    have moved : (bottom::Γ)[m+(d+1)+1]? = some bottom := by
      rw [← Nat.add_assoc]
      exact o
    obtain ⟨_,y⟩ := ih next moved later (v := bottom) rfl
    have x : Deriv (k+2) Γ (.var 0) v := .var key
    have right := Deriv.lam clBottom (keep next (x.shift c) y)
    have left := openPoly (k := k+1) (.var (env i)) (by omega)
      (arrowsScope k clBottom)
    exact ⟨_,.app (Overlay.split (Nat.le_refl _) c left right) (dummyAt _ _ o clBottom)⟩

theorem freeGroup (c : Clean (.scope 0) Γ) (o : Γ[m]? = some bottom)
    (env : ∀ i : Fin m, Γ[i.val]? = some poly) (cs : List (Fin m)) :
    Pass (k+1) Γ (groupTest k cs) := by
  have l := longClosed k
  have next := List.forall_mem_cons.mpr ⟨l,c⟩
  obtain ⟨_,y⟩ := freeChain (cs := cs) (d := 0) (k := k) next (by exact o)
    (fun i => env i) (v := longType k) rfl
  exact ⟨_,.app (.lam l y) (dummyAt _ _ o clBottom)⟩

theorem hitAbove (k : Nat) (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) :
    Typable (k+2) (hitTerm k cs es) := by
  apply assemble (fun _ => poly) (fun _ _ => identPoly _ _)
  intro Γ c o env
  rw [Wants,requests,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map]
  refine ⟨fun s _ => freeGroup c o env s,?_⟩
  intro e _
  have f (i : Fin m) := openPoly (k := k+1) (.var (env i)) (by omega) clBottom
  exact ⟨_,.app (f e.2) (.app (f e.1) (.var o))⟩

theorem hitBelow {cs : List (List (Fin m))} (pos : 2 ≤ k+1) (has : cs ≠ [])
    (es : List (Fin m × Fin m)) (low : j ≤ k) :
    ¬ Typable j (hitTerm k cs es) := by
  intro h
  cases k with
  | zero => omega
  | succ r =>
    have e := (readAt (k := r) (r := r+1) (by omega) (monotone low h)).2 has
    omega

/-- Keep the untyped term fixed and vary only its testing order j. -/
theorem hitSpectrum (pos : 2 ≤ k+1) (cs : List (List (Fin m)))
    (es : List (Fin m × Fin m)) (j : Nat) :
    Typable j (hitTerm k cs es) ↔
      cs = [] ∨ k+2 ≤ j ∨ (k+1 ≤ j ∧ IndependentHit cs es) := by
  constructor
  · intro h
    by_cases e : cs = []
    · exact .inl e
    by_cases up : k+2 ≤ j
    · exact .inr (.inl up)
    have lo : k+1 ≤ j := Nat.lt_of_not_le (fun u => hitBelow pos e es u h)
    exact .inr (.inr ⟨lo,readHit (monotone (by omega) h)⟩)
  · rintro (rfl|hi|⟨le,w⟩)
    · exact noGroups _ _ _
    · exact monotone hi (hitAbove _ _ _)
    · exact monotone le (buildHit pos w)

end FrontierResearch.Copies

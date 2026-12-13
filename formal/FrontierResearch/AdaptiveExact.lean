import FrontierResearch.AdaptiveView

namespace FrontierResearch.Adaptive
open Term Blot Column

/-- A bijective matching of the two pointed transition systems.
Field and inverse are only required on related vertices. Every vertex
reachable by a finite path is covered by the two move clauses. -/
structure Iso (n : Nat) (obs : Term → Term → Prop) (s t : Term) (r : Term → Term → Prop) : Prop where
  start : r s t
  uniqueRight : ∀ ⦃a b c⦄, r a b → r a c → b = c
  uniqueLeft : ∀ ⦃a b c⦄, r b a → r c a → b = c
  shape : ∀ ⦃a b⦄, r a b → Silent.Shape a b
  view : ∀ ⦃a b⦄, r a b → obs a b
  leave : ∀ ⦃a b⦄, r a b → Exits a b ∧ Exits b a
  forward : ∀ ⦃a b k u⦄, r a b → Move n a k u → ∃ v, Move n b k v ∧ r u v
  backward : ∀ ⦃a b k v⦄, r a b → Move n b k v → ∃ u, Move n a k u ∧ r u v

def SameGame (n : Nat) (obs : Term → Term → Prop) (s t : Term) :=
  ∃ r, Iso n obs s t r

/-- Restrict the observation at just one link. -/
def Selector (x : Term) := Scoped 0 x ∧ ∃ k i, x = wrap k (.var i)

theorem selector (n : Nat) (i : Fin h) : Selector (pick n i.succ) :=
  ⟨(base n i i).closed,_,_,chain _ _⟩

/-- Reveal the entire syntax. Only when the right operand is a
closed selector is its final index seen through the given answer. -/
def View (read : Term → α) : Term → Term → Prop
  | .app l x, .app m y => l = m ∧ (x = y ∨ (Selector x ∧ Selector y ∧ read x = read y))
  | s,t => s = t

theorem matching {read : Term → α} {i j k : Fin h}
    (equal : read (pick n j.succ) = read (pick n k.succ)) :
    SameGame n (View read) ((line n i).run j.succ) ((line n i).run k.succ) := by
  have g := base n i j
  have a := base n i k
  refine ⟨Track (line n i).fn (pick n j.succ) (pick n k.succ),.live (.refl _),
    fun _ _ _ e => unique g.closed e,fun _ _ _ e b => unique a.closed (reverse e) (reverse b),
    ?_,?_,fun _ _ e => ⟨exits e,exits (reverse e)⟩,fun _ _ _ _ e => follow g a e,?_⟩
  · intro l r z
    cases z with
    | lost => exact Silent.identicalShape _
    | live => exact ⟨Silent.identicalShape _,sibling _ _ _⟩
  · intro l r z
    cases z with
    | lost => cases l <;> simp [View]
    | live => exact ⟨rfl,.inr ⟨selector n j,selector n k,equal⟩⟩
  · intro l r m t z e
    obtain ⟨_,v,d⟩ := follow a g (reverse z) e
    exact ⟨_,v,reverse d⟩

/-- At a single width, even the entire intervention graph must
distinguish all h later links or miss a pair of opposite answers. -/
theorem collision {read : Term → α} (pos : 2 ≤ n) {i j : Fin h} (ne : i ≠ j)
    (equal : read (pick n i.succ) = read (pick n j.succ)) :
    ∃ t u, Scoped 0 t ∧ Scoped 0 u ∧ SameGame n (View read) t u ∧
      ¬ Typable n t ∧ Typable n u := by
  exact ⟨(line n i).run i.succ,(line n i).run j.succ,Rows.closed _ _,Rows.closed _ _,
    matching equal,fun a => (off pos i _).mp a rfl,(off pos i _).mpr (by simpa using ne)⟩

theorem missed (pos : 2 ≤ n) {α : Type} (size : Monadic.Small α) (read : Term → α) :
    ∃ t u, Scoped 0 t ∧ Scoped 0 u ∧ SameGame n (View read) t u ∧
      ¬ Typable n t ∧ Typable n u := by
  obtain ⟨xs,cover⟩ := size
  let p := fun i : Fin (xs.length+1) => read (pick n i.succ)
  apply Classical.byContradiction
  intro no
  have inj : ∀ ⦃i j⦄, p i = p j → i = j := by
    intro i j e
    exact Classical.byContradiction fun ne => no (collision pos ne e)
  have dist : ((List.finRange (xs.length+1)).map p).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun i e => i (inj e)))
  have count := dist.length_le_of_subset (l₂ := xs) (fun {_} _ => cover _)
  simp at count
  omega

/-- The observer may use any property of the entire system that
respects a labelled isomorphism, with no effectiveness assumption. -/
theorem impossible (pos : 2 ≤ n) {α : Type} (size : Monadic.Small α) (read : Term → α)
    (decide : Term → Prop)
    (invariant : ∀ t u, Scoped 0 t → Scoped 0 u → SameGame n (View read) t u →
      (decide t ↔ decide u)) :
    ¬ ∀ t, Scoped 0 t → (decide t ↔ Typable n t) := by
  obtain ⟨t,u,c,d,e,l,r⟩ := missed pos size read
  intro exactOn
  exact l ((exactOn t c).mp ((invariant _ _ c d e).mpr ((exactOn u d).mpr r)))

end FrontierResearch.Adaptive

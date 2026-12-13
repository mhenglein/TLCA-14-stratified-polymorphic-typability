import FrontierResearch.MonadicTree

namespace FrontierResearch.Monadic

def Small (α : Type) := ∃ xs : List α, ∀ x, x ∈ xs

theorem booleans : Small Bool := ⟨[false,true],by intro x; cases x <;> simp⟩

theorem propositions : Small Prop := by
  refine ⟨[True,False],fun p => ?_⟩
  by_cases b : p <;> simp [b]

theorem product (l : Small α) (r : Small β) : Small (α × β) := by
  obtain ⟨xs,h⟩ := l
  obtain ⟨ys,k⟩ := r
  refine ⟨xs.flatMap fun x => ys.map (fun y => (x,y)),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,h x,List.mem_map.mpr ⟨y,k y,rfl⟩⟩

def subsets : List α → List (α → Prop)
  | [] => [fun _ => False]
  | x :: xs => subsets xs ++ (subsets xs).map (fun p y => y = x ∨ p y)

theorem listed (p : α → Prop) (h : ∀ x, p x → x ∈ xs) : p ∈ subsets xs := by
  induction xs generalizing p with
  | nil =>
    have e : p = fun _ => False := funext fun x => propext ⟨fun a => by
      have := h x a; contradiction,False.elim⟩
    rw [e]
    exact List.mem_cons_self
  | cons x xs ih =>
    rw [subsets,List.mem_append]
    by_cases b : p x
    · right
      let q := fun y => p y ∧ y ≠ x
      have sub : ∀ y, q y → y ∈ xs := fun y z =>
        (List.mem_cons.mp (h y z.1)).resolve_left z.2
      refine List.mem_map.mpr ⟨q,ih q sub,funext fun y => propext ?_⟩
      by_cases e : y = x
      · simp [e,b]
      · simp [e,q]
    · exact .inl (ih _ (fun y z => (List.mem_cons.mp (h y z)).resolve_left
        (fun e => b (e ▸ z))))

theorem powerset (h : Small α) : Small (α → Prop) := by
  obtain ⟨xs,r⟩ := h
  exact ⟨subsets xs,fun p => listed p fun x _ => r x⟩

/-- All the summaries obtainable by choosing a set in this region.
The outer test does not have to predict which subset will be used. -/
def possible (s : Tree (α × Bool) → β) (t : Tree α) (b : β) :=
  ∃ x, dropBit x = t ∧ s x = b

/-- Transport a chosen set through all the replacements at once.
Every outside bit is unchanged. The marked copies can vary independently. -/
theorem transport {s : Tree (α × Bool) → β} (m : Match (possible s) t u)
    (e : dropBit x = t) : ∃ y, dropBit y = u ∧ Match s x y := by
  induction m generalizing x with
  | same =>
    cases x with
    | var a i => exact ⟨_,e,.same⟩
    | lam | app => cases e
  | lam _ ih =>
    cases x with
    | lam a b =>
      simp only [dropBit,Tree.lam.injEq] at e
      obtain ⟨y,w,z⟩ := ih e.2
      exact ⟨.lam a y,by simp only [dropBit,w,e.1],.lam z⟩
    | var | app => cases e
  | app _ _ l r =>
    cases x with
    | app a b c =>
      simp only [dropBit,Tree.app.injEq] at e
      obtain ⟨y,w,z⟩ := l e.2.1
      obtain ⟨v,p,q⟩ := r e.2.2
      exact ⟨.app a y v,by simp only [dropBit,w,p,e.1],.app z q⟩
    | var | lam => cases e
  | @piece t u ct cu same =>
    have a : possible s t (s x) := ⟨x,e,rfl⟩
    rw [same] at a
    obtain ⟨y,w,p⟩ := a
    exact ⟨y,w,.piece (by rwa [← forget x,e]) (by rwa [← forget y,w]) p.symm⟩

def Profile (p : Tree α → Prop) :=
  ∃ β : Type, Small β ∧ ∃ s : Tree α → β, ∀ ⦃t u⦄, Match s t u → (p t ↔ p u)

theorem project {p : Tree (α × Bool) → Prop} (h : Profile p) :
    Profile (fun t => ∃ x, dropBit x = t ∧ p x) := by
  obtain ⟨β,b,s,keep⟩ := h
  have transfer {t u : Tree α} (m : Match (possible s) t u)
      (h : ∃ x, dropBit x = t ∧ p x) : ∃ y, dropBit y = u ∧ p y := by
    obtain ⟨x,e,f⟩ := h
    obtain ⟨y,w,z⟩ := transport m e
    exact ⟨y,w,(keep z).mp f⟩
  exact ⟨_,powerset b,possible s,fun _ _ m => ⟨transfer m,transfer (flip m)⟩⟩

/-- Finite composition for the binding graph of a closed region. -/
theorem profile {p : Tree α → Prop} (q : Query p) (h : Small α) : Profile p := by
  induction q with
  | root r =>
    refine ⟨_,h,Tree.root,?_⟩
    intro t u m
    have z : t.root = u.root := by cases m <;> first | rfl | assumption
    exact iff_of_eq (congrArg r z)
  | edge r =>
    exact ⟨_,product h propositions,localInfo r,fun _ _ m => (localMatch r m []).2⟩
  | neg _ ih =>
    obtain ⟨β,b,s,k⟩ := ih h
    exact ⟨β,b,s,fun _ _ m => not_congr (k m)⟩
  | both _ _ l r =>
    obtain ⟨β,b,s,k⟩ := l h
    obtain ⟨γ,c,v,w⟩ := r h
    refine ⟨_,product b c,fun t => (s t,v t),fun _ _ m => ?_⟩
    exact and_congr (k (refineMatch (fun _ _ e => congrArg Prod.fst e) m))
      (w (refineMatch (fun _ _ e => congrArg Prod.snd e) m))
  | choose _ ih => exact project (ih (product h booleans))

end FrontierResearch.Monadic

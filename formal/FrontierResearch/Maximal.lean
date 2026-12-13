import FrontierResearch.EtaRun

namespace FrontierResearch

/-- Arbitrary strong beta paths. No restriction on the chosen redex. -/
inductive Steps : Nat → Term → Term → Prop where
  | nil : Steps 0 t t
  | cons : Beta t p u → Steps k u v → Steps (k+1) t v

def Diverges (t : Term) := ∃ f : Nat → Term, f 0 = t ∧
  ∀ j, ∃ p, Beta (f j) p (f (j+1))

theorem Chain.path (c : Chain k t u) : Steps k t u ∧ Final u := by
  induction c with
  | stop h => exact ⟨.nil,h⟩
  | next e _ h =>
    obtain ⟨_,q,_⟩ := e
    exact ⟨.cons q h.1,h.2⟩

/-- Any prefix, allowing arbitrary addresses, leaves a chain to the
same endpoint with exactly the complementary length. -/
theorem Chain.suffix (c : Chain k t u) (p : Steps j t v) :
    ∃ l, k = j+l ∧ Chain l v u := by
  induction c generalizing j v with
  | stop h =>
    cases p with
    | nil => exact ⟨0,rfl,.stop h⟩
    | cons a _ => exact (h a).elim
  | next q r ih =>
    cases p with
    | nil => exact ⟨_,(Nat.zero_add _).symm,.next q r⟩
    | cons a b =>
      obtain ⟨_,_,s⟩ := q
      obtain ⟨_,rfl⟩ := s a
      obtain ⟨l,e,f⟩ := ih b
      exact ⟨l,by omega,f⟩

theorem Chain.maximal (c : Chain k t u) (p : Steps j t v) (z : Final v) :
    j = k ∧ v = u := by
  obtain ⟨l,e,f⟩ := c.suffix p
  cases f with
  | stop => exact ⟨by omega,rfl⟩
  | next q _ =>
    obtain ⟨_,a,_⟩ := q
    exact (z a).elim

theorem Chain.finite (c : Chain k t u) : ¬ Diverges t := by
  rintro ⟨f,rfl,g⟩
  have prefixes : ∀ j i, Steps j (f i) (f (i+j)) := by
    intro j
    induction j with
    | zero => exact fun _ => .nil
    | succ j h =>
      intro i
      obtain ⟨_,a⟩ := g i
      rw [show i+(j+1) = i+1+j by omega]
      exact .cons a (h _)
  obtain ⟨l,e,_⟩ := c.suffix (prefixes (k+1) 0)
  omega

theorem everyEtaRun (k : Nat) :
    let t := Term.app dup (eta k)
    Steps (k+2) t (eta k) ∧ Final (eta k) ∧ ¬ Diverges t ∧
      ∀ j v, Steps j t v → Final v → j = k+2 ∧ v = eta k := by
  have c := etaRunAll k
  exact ⟨c.path.1,c.path.2,c.finite,fun _ _ p h => c.maximal p h⟩

theorem divergentControl : Diverges (.app dup dup) :=
  ⟨fun _ => .app dup dup,rfl,fun _ => ⟨[],.root⟩⟩

end FrontierResearch

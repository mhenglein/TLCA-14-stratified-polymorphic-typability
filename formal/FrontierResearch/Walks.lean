import FrontierResearch.Colouring

namespace FrontierResearch
open Fact
variable {V : Type} {G : Graph V}

/-- One directed edge, ignoring which branch was taken. -/
inductive Edge (G : Graph V) : V → V → Prop where
  | left : tag v (.fork a b) ∈ G → Edge G v a
  | right : tag v (.fork a b) ∈ G → Edge G v b
  | unary : tag v (.box a) ∈ G → Edge G v a

inductive Walk (G : Graph V) : V → Nat → Prop where
  | stop : Walk G v 0
  | step : Edge G v w → Walk G w k → Walk G v (k+1)

/-- A test carried by a walk. A unary edge advances a scope counter.
A forbidden colour stays constant along the walk. -/
inductive Carries (G : Graph V) : Guard → V → Prop where
  | start : test g v ∈ G → Carries G g v
  | left : Carries G g v → tag v (.fork a b) ∈ G → Carries G g a
  | right : Carries G g v → tag v (.fork a b) ∈ G → Carries G g b
  | unary : Carries G g v → tag v (.box a) ∈ G → Carries G g.down a

/-- Four forbidden configurations on the graph after balanced matching. -/
inductive Bad (G : Graph V) : Prop where
  | clash : tag v a ∈ G → tag v b ∈ G → a ≠ b → Bad G
  | loop : Walk G v (G.length+1) → Bad G
  | colour : Carries G (.fresh x) v → tag v (.atom x) ∈ G → Bad G
  | escape : Carries G (.scope d) v → tag v (.ref i) ∈ G → d ≤ i → Bad G

theorem Edge.falls (e : Edge G v w) (p : Pass G r s z) : r w < r v := by
  cases e with
  | left a => exact (p.lower a).1
  | right a => exact (p.lower a).2
  | unary a => exact p.lower a

def source : Fact V → V
  | .tag v _ | .test _ v => v

theorem Edge.parent (e : Edge G v w) : v ∈ G.map source := by
  cases e <;> exact List.mem_map_of_mem (f := source) (by assumption)

theorem Walk.distinct (h : Walk G v k) (p : Pass G r s z) :
    ∃ L : List V, L.Nodup ∧ L ⊆ G.map source ∧ L.length = k ∧ ∀ x ∈ L, r x ≤ r v := by
  induction h with
  | stop => exact ⟨[],by simp⟩
  | @step v w k e _ i =>
    obtain ⟨L,d,j,t,f⟩ := i
    have lt := e.falls p
    refine ⟨v :: L,List.nodup_cons.mpr ⟨?_,d⟩,?_,by simp [t],?_⟩
    · intro h; have := f _ h; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact e.parent
      · exact j h
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (f _ h) (Nat.le_of_lt lt)

theorem Carries.holds (h : Carries G g v) (p : Pass G r s z) : s g v := by
  induction h with
  | start a => exact p.init a
  | left _ a i => exact (p.step a i).1
  | right _ a i => exact (p.step a i).2
  | unary _ a i => exact p.step a i

theorem Bad.reject (h : Bad G) (p : Good G) : False := by
  obtain ⟨r,s,z,q⟩ := p
  cases h with
  | clash l k ne => exact ne (q.unique l k)
  | loop w =>
    obtain ⟨_,d,j,t,_⟩ := w.distinct q
    have := d.length_le_of_subset j
    rw [t,List.length_map] at this
    omega
  | colour a e => exact (q.step e (a.holds q)) rfl
  | escape a e le => exact Nat.not_lt_of_ge le (q.step e (a.holds q))

theorem Walk.longest (p : ¬ Bad G) (v : V) :
    ∃ k, Walk G v k ∧ ¬ Walk G v (k+1) := by
  suffices s : ∀ m, ¬ Walk G v (m+1) → ∃ k, Walk G v k ∧ ¬ Walk G v (k+1) from
    s G.length (fun w => p (.loop w))
  intro m
  induction m with
  | zero => exact fun h => ⟨0,.stop,h⟩
  | succ k i =>
    intro h
    by_cases e : Walk G v (k+1)
    · exact ⟨_,e,h⟩
    · exact i e

theorem Walk.shorter (h : Walk G v k) (le : j ≤ k) : Walk G v j := by
  induction h generalizing j with
  | stop => have : j = 0 := by omega
            subst j; exact .stop
  | step e _ i =>
    cases j with
    | zero => exact .stop
    | succ j => exact .step e (i (by omega))

theorem Carries.spare (G : Graph V) : ∃ z, ∀ g v, Carries G g v → g.atomOK z := by
  have s : ∃ z, ∀ x v, Fact.test (.fresh x) v ∈ G → x < z := by
    induction G with
    | nil => exact ⟨0,by simp⟩
    | cons e l ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨max z (sizeOf e + 1), ?_⟩
      intro x v hx
      rcases List.mem_cons.mp hx with rfl | h
      · simp; omega
      · have := hz _ _ h; omega
  obtain ⟨z,hz⟩ := s
  refine ⟨z,?_⟩
  intro g v h
  induction h with
  | @start g v t =>
    cases g with
    | fresh x => exact Nat.ne_of_lt (hz _ _ t)
    | scope => trivial
  | left _ _ i | right _ _ i => exact i
  | @unary g _ _ _ _ i => cases g <;> exact i

theorem walkCriterion (G : Graph V) : Good G ↔ ¬ Bad G := by
  refine ⟨fun p h => h.reject p,?_⟩
  intro p
  let r := fun v => (Walk.longest p v).choose
  have lower : ∀ {a b}, Edge G a b → r b < r a := by
    intro a b e
    have hb : Walk G b (r b) := (Walk.longest p b).choose_spec.1
    have ha : ¬Walk G a (r a+1) := (Walk.longest p a).choose_spec.2
    by_cases l : r b < r a
    · exact l
    · exact (ha ((Walk.step e hb).shorter (by omega))).elim
  obtain ⟨z,v⟩ := Carries.spare G
  refine ⟨r,Carries G,z,⟨?_,?_,fun h => .start h,?_,fun h => v _ _ h⟩⟩
  · intro a b c u w
    by_cases e : b = c
    · exact e
    · exact (p (.clash u w e)).elim
  · intro a t f
    cases t with
    | atom | ref => trivial
    | box => exact lower (.unary f)
    | fork => exact ⟨lower (.left f),lower (.right f)⟩
  · intro a t g e h
    cases t with
    | box => exact .unary h e
    | fork => exact ⟨.left h e,.right h e⟩
    | atom x =>
      cases g with
      | scope => trivial
      | fresh y => intro eq; subst y; exact p (.colour h e)
    | ref i =>
      cases g with
      | fresh => trivial
      | scope d => exact Nat.lt_of_not_ge (fun le => p (.escape h e le))

def clear (G : Graph V) := ¬ Bad (G.map (Fact.rename (fuse G)))

theorem noForbiddenWalks (n : Nat) (t : Term) :
    Typable n t ↔ ∃ P : Coloured, P.erase = t ∧ P.fits n ∧ clear (outline t P).graph := by
  simp only [colouring,Colourable,clear,Saturates,walkCriterion]

end FrontierResearch

import FrontierResearch.Syntax

namespace FrontierResearch
variable {V : Type}

inductive Tag (V : Type) where
  | atom (x : Nat)
  | ref (i : Nat)
  | fork (l r : V)
  | box (v : V)

inductive Fact (V : Type) where
  | tag (v : V) (t : Tag V)
  | test (g : Guard) (v : V)

abbrev Graph (V : Type) := List (Fact V)

def Tag.lower (r : V → Nat) (v : V) : Tag V → Prop
  | .fork a b => r a < r v ∧ r b < r v
  | .box a => r a < r v
  | _ => True

def Tag.check (s : Guard → V → Prop) (g : Guard) : Tag V → Prop
  | .atom x => g.atomOK x
  | .ref i => g.refOK i
  | .fork a b => s g a ∧ s g b
  | .box a => s g.down a

/-- A topological numbering and any closed set of propagated tests suffice.
    Only edges explicitly requested by the decoration count. -/
structure Pass (G : Graph V) (rank : V → Nat) (s : Guard → V → Prop) (z : Nat) : Prop where
  unique : ∀ {v a b}, Fact.tag v a ∈ G → Fact.tag v b ∈ G → a = b
  lower : ∀ {v t}, Fact.tag v t ∈ G → t.lower rank v
  init : ∀ {g v}, Fact.test g v ∈ G → s g v
  step : ∀ {v t g}, Fact.tag v t ∈ G → s g v → t.check s g
  spare : ∀ {g v}, s g v → g.atomOK z

def Good (G : Graph V) := ∃ r s z, Pass G r s z

def Tag.read (f : V → Ty) : Tag V → Ty
  | .atom x => .atom x
  | .ref i => .ref i
  | .fork a b => .arr (f a) (f b)
  | .box a => .all (f a)

def Fact.holds (f : V → Ty) : Fact V → Prop
  | .tag v t => f v = t.read f
  | .test g v => (f v).ok g

def Models (f : V → Ty) (G : Graph V) := ∀ e ∈ G, e.holds f

@[simp] theorem models_append : Models f (G ++ H) ↔ Models f G ∧ Models f H := by
  simp [Models, or_imp, forall_and]

@[simp] theorem models_cons : Models f (e :: G) ↔ e.holds f ∧ Models f G := by
  simp [Models]

@[simp] theorem models_nil : Models f [] := by simp [Models]

namespace Pass
variable {G : Graph V} {r : V → Nat} {s : Guard → V → Prop} {z : Nat}

/-- Every vertex admits a value respecting its propagated tests. Build all
    vertices coherently by induction through the ranks. -/
theorem solve (p : Pass G r s z) : ∃ f, Models f G := by
  classical
  let E (v : V) (t : Tag V) := Fact.tag v t ∈ G
  suffices h : ∀ k : Nat, ∃ f : V → Ty, ∀ v, r v < k →
      (∀ t, E v t → f v = t.read f) ∧ (∀ g, s g v → (f v).ok g) by
    have bound : ∃ k, ∀ e ∈ G, r (match e with
        | Fact.tag v _ => v | .test _ v => v) < k := by
      generalize G = L
      induction L with
      | nil => exact ⟨0, by simp⟩
      | cons a l ih =>
        obtain ⟨k, hk⟩ := ih
        let u := match a with | Fact.tag v _ => v | .test _ v => v
        refine ⟨max k (r u + 1), ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | hl
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
        · exact Nat.lt_of_lt_of_le (hk e hl) (Nat.le_max_left _ _)
    obtain ⟨k, hk⟩ := bound
    obtain ⟨f, hf⟩ := h k
    refine ⟨f, ?_⟩
    intro e he
    cases e with
    | tag v t => exact (hf v (hk _ he)).1 t he
    | test g v => exact (hf v (hk _ he)).2 g (p.init he)
  intro k
  induction k with
  | zero => exact ⟨fun _ => .atom z, by simp⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    let next (v : V) : Ty :=
      if r v < k then f v else
      if ex : ∃ t, E v t then ex.choose.read f else .atom z
    have old {v} (h : r v < k) : next v = f v := by simp [next, h]
    have same {v t} (lt : r v < k+1) (e : E v t) : t.read next = t.read f := by
      have l := p.lower e
      cases t with
      | atom | ref => rfl
      | fork a b =>
        change r a < r v ∧ r b < r v at l
        simp [Tag.read, old (v := a) (by omega), old (v := b) (by omega)]
      | box a =>
        change r a < r v at l
        simp [Tag.read, old (v := a) (by omega)]
    refine ⟨next, ?_⟩
    intro v hv
    by_cases lt : r v < k
    · exact ⟨fun t e => (old lt).trans (((hf v lt).1 t e).trans (same hv e).symm),
             fun g a => (old lt).symm ▸ (hf v lt).2 g a⟩
    by_cases ex : ∃ t, E v t
    · have eq : ∀ t, E v t → next v = t.read f := by
        intro t ht
        simp only [next, if_neg lt, dif_pos ex, p.unique ex.choose_spec ht]
      refine ⟨fun t e => (eq t e).trans (same hv e).symm, ?_⟩
      intro g hg
      obtain ⟨t, ht⟩ := ex
      rw [eq t ht]
      have a := p.step ht hg
      have b := p.lower ht
      cases t with
      | atom | ref => exact a
      | fork l m =>
        change r l < r v ∧ r m < r v at b
        exact ⟨(hf l (by omega)).2 _ a.1, (hf m (by omega)).2 _ a.2⟩
      | box l =>
        change r l < r v at b
        exact (hf l (by omega)).2 _ a
    · refine ⟨fun t e => False.elim (ex ⟨t,e⟩), ?_⟩
      intro g hg
      simp only [next, if_neg lt, dif_neg ex]
      exact p.spare hg
end Pass

/-- Extraction uses equal subtrees as a common port name. -/
theorem extractGraph {G : Graph Ty} (h : Models id G) : Good G := by
  have spare : ∃ z, ∀ g v, Fact.test g v ∈ G → g.atomOK z := by
    suffices a : ∃ z, ∀ x v, Fact.test (.fresh x) v ∈ G → x < z by
      obtain ⟨z, hz⟩ := a
      refine ⟨z, ?_⟩
      intro g v hv
      cases g with
      | fresh x => exact Nat.ne_of_lt (hz x v hv)
      | scope => trivial
    clear h
    induction G with
    | nil => exact ⟨0, by simp⟩
    | cons e l ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨max z (sizeOf e + 1), ?_⟩
      intro x v hx
      rcases List.mem_cons.mp hx with rfl | a
      · simp; omega
      · exact Nat.lt_of_lt_of_le (hz x v a) (Nat.le_max_left _ _)
  obtain ⟨z, hz⟩ := spare
  have eq {v t} (a : Fact.tag v t ∈ G) : v = t.read id := h _ a
  refine ⟨sizeOf, fun g v => v.ok g ∧ g.atomOK z, z, ?_, ?_, ?_, ?_, ?_⟩
  · intro v a b ha hb
    have e := (eq ha).symm.trans (eq hb)
    cases a <;> cases b <;> simp_all only [Tag.read, id_eq,
      Ty.arr.injEq, Ty.all.injEq, Ty.atom.injEq, Ty.ref.injEq] <;> grind
  · intro v t hv
    rw [eq hv]
    cases t <;> simp [Tag.lower, Tag.read] <;> omega
  · intro g v hv
    exact ⟨h _ hv, hz _ _ hv⟩
  · intro v t g hv a
    rw [eq hv] at a
    cases t with
    | atom | ref => exact a.1
    | fork => exact ⟨⟨a.1.1,a.2⟩,⟨a.1.2,a.2⟩⟩
    | box => exact ⟨a.1, by cases g <;> exact a.2⟩
  · exact fun a => a.2
end FrontierResearch

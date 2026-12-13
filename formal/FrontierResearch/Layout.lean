import FrontierResearch.Closure

namespace FrontierResearch

/-- An interface X with a fixed collection of internal vertices. Only endpoints
of arcs and tests matter, even when an external supply is infinite. -/
structure Layout (X : Type) where
  inner : Type
  eqInner : DecidableEq inner
  graph : Graph (X ⊕ inner)

namespace Layout
variable {X : Type}

def plain (G : Graph X) : Layout X := ⟨Empty, inferInstance, G.map (Fact.rename Sum.inl)⟩

def pair (A B : Layout X) : Layout X :=
  letI := A.eqInner
  letI := B.eqInner
  ⟨A.inner ⊕ B.inner, inferInstance, A.graph.map (Fact.rename (Sum.map id Sum.inl)) ++
    B.graph.map (Fact.rename (Sum.map id Sum.inr))⟩

infixr:60 " ⊗ₗ " => pair

/-- Reserve one internal vertex and expose it as none to the inner layout. -/
def hide (A : Layout (Option X)) : Layout X :=
  letI := A.eqInner
  ⟨Option A.inner, inferInstance, A.graph.map (Fact.rename (fun
    | .inl none => .inr none
    | .inl (some x) => .inl x
    | .inr y => .inr (some y)))⟩

def tag (x : X) (a : Tag X) := plain [Fact.tag x a]
def test (g : Guard) (x : X) := plain [Fact.test g x]
def checkAll (g : Guard) (xs : List X) := plain (tests g xs)

/-- A private common parent forces identification of its two unary targets. -/
def tie (x y : X) : Layout X :=
  hide (tag none (.box (some x)) ⊗ₗ tag none (.box (some y)))

/-- Proof interface only. The structural test uses the graph directly. -/
def Real (A : Layout X) (f : X → Ty) := ∃ g, Models (Sum.elim f g) A.graph

theorem passes (A : Layout X) : Saturates A.graph ↔ ∃ f, A.Real f := by
  rw [saturation]
  constructor
  · rintro ⟨h,m⟩
    refine ⟨h ∘ Sum.inl, h ∘ Sum.inr, ?_⟩
    have e : Sum.elim (h ∘ Sum.inl) (h ∘ Sum.inr) = h := by funext i; cases i <;> rfl
    rwa [e]
  · rintro ⟨_,_,m⟩; exact ⟨_,m⟩

@[simp] theorem realPlain {G : Graph X} : (plain G).Real f ↔ Models f G := by
  simp only [Real,plain,transport]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨fun _ => .atom 0,h⟩⟩

theorem changeModel {r s : X → Ty} {G : Graph X} (m : Models r G) (h : r = s) : Models s G := h ▸ m

@[simp] theorem realPair (A B : Layout X) :
    (A ⊗ₗ B).Real f ↔ A.Real f ∧ B.Real f := by
  simp only [Real,pair,models_append,transport]
  constructor
  · rintro ⟨g,l,r⟩
    have e : ∀ {Y : Type} (u : Y → A.inner ⊕ B.inner),
        Sum.elim f g ∘ Sum.map id u = Sum.elim f (g ∘ u) := by
      intro Y u; funext i; cases i <;> rfl
    exact ⟨⟨_,e Sum.inl ▸ l⟩,⟨_,e Sum.inr ▸ r⟩⟩
  · rintro ⟨⟨u,l⟩,v,r⟩
    refine ⟨Sum.elim u v, ?_,?_⟩
    · apply changeModel l
      funext i; cases i <;> rfl
    · apply changeModel r
      funext i; cases i <;> rfl

def add (f : X → Ty) (u : Ty) : Option X → Ty
  | none => u
  | some x => f x

@[simp] theorem add_none : add f u none = u := rfl
@[simp] theorem add_some : add f u (some x) = f x := rfl

@[simp] theorem realHide (A : Layout (Option X)) :
    (hide A).Real f ↔ ∃ u, A.Real (add f u) := by
  simp only [Real,hide,transport]
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g none,g ∘ some,?_⟩
    apply changeModel h
    funext i
    rcases i with (_|x)|y <;> rfl
  · rintro ⟨x,g,h⟩
    refine ⟨add g x,?_⟩
    apply changeModel h
    funext i
    rcases i with (_|i)|j <;> rfl

@[simp] theorem realTag (v : X) (t : Tag X) :
    (tag v t).Real f ↔ f v = t.read f := by simp [tag,Fact.holds]

@[simp] theorem realTest (g : Guard) (v : X) :
    (test g v).Real f ↔ (f v).ok g := by simp [test,Fact.holds]

@[simp] theorem realAll (g : Guard) (vs : List X) :
    (checkAll g vs).Real f ↔ Clean g (vs.map f) := by simp [checkAll,models_tests]

@[simp] theorem realTie (x y : X) : (tie x y).Real f ↔ f x = f y := by
  simp [tie,Tag.read]

end Layout
end FrontierResearch

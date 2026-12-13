import FrontierResearch.Criterion
namespace FrontierResearch
open Fact
variable {V W : Type}

def Tag.rename (p : V → W) : Tag V → Tag W
  | .atom x => .atom x
  | .ref i => .ref i
  | .fork a b => .fork (p a) (p b)
  | .box a => .box (p a)

def Fact.rename (p : V → W) : Fact V → Fact W
  | .tag v t => .tag (p v) (t.rename p)
  | .test g v => .test g (p v)

theorem transport (p : V → W) (f : W → Ty) (G : Graph V) :
    Models f (G.map (Fact.rename p)) ↔ Models (f ∘ p) G := by
  simp only [Models, List.forall_mem_map]
  apply forall_congr'
  intro e
  cases e with
  | test => rfl
  | tag _ t => cases t <;> rfl

/-- Only equal parents force corresponding children to coincide.
    There is no reverse rule. -/
inductive Forced (G : Graph V) : V → V → Prop where
  | refl : Forced G v v
  | symm : Forced G v w → Forced G w v
  | trans : Forced G v w → Forced G w z → Forced G v z
  | left : Forced G v w → tag v (.fork a b) ∈ G → tag w (.fork c d) ∈ G → Forced G a c
  | right : Forced G v w → tag v (.fork a b) ∈ G → tag w (.fork c d) ∈ G → Forced G b d
  | child : Forced G v w → tag v (.box a) ∈ G → tag w (.box b) ∈ G → Forced G a b

theorem Forced.agree {f : V → Ty} (h : Forced G v w) (m : Models f G) : f v = f w := by
  induction h with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | left _ a b i | right _ a b i | child _ a b i =>
    have l := m _ a
    have r := m _ b
    simp only [Fact.holds, Tag.read] at l r
    rw [l,r] at i
    injection i <;> assumption

def ports (G : Graph V) : Setoid V :=
  ⟨Forced G, fun _ => .refl, fun h => .symm h, fun a b => .trans a b⟩

def fuse (G : Graph V) := Quotient.mk (ports G)

def Saturates (G : Graph V) := Good (G.map (Fact.rename (fuse G)))

theorem coherent {f : V → Ty} (m : Models f G)
    (e : fuse G v = fuse G w) (a : tag v t ∈ G) (b : tag w u ∈ G) :
    t.rename (fuse G) = u.rename (fuse G) := by
  have q : Forced G v w := Quotient.exact e
  have l : f v = t.read f := m _ a
  have r : f w = u.read f := m _ b
  have eq := (l.symm.trans (q.agree m)).trans r
  have lift {x y} (h : Forced G x y) : fuse G x = fuse G y := Quotient.sound h
  cases t <;> cases u <;> simp [Tag.read] at eq <;> simp [Tag.rename, *]
  · exact ⟨lift (.left q a b), lift (.right q a b)⟩
  · exact lift (.child q a b)

theorem saturate {f : V → Ty} (m : Models f G) : Saturates G := by
  have g : Good (G.map (Fact.rename f)) := extractGraph ((transport f id G).mpr m)
  obtain ⟨r,s,z,p⟩ := g
  let u : Quotient (ports G) → Ty := Quotient.lift f (fun _ _ h => Forced.agree h m)
  have edge {v t} (h : tag v t ∈ G) :
      tag (f v) (t.rename f) ∈ G.map (Fact.rename f) := List.mem_map_of_mem h
  refine ⟨r ∘ u, fun g v => s g (u v), z, ?_, ?_, ?_, ?_, ?_⟩
  · intro v a b ha hb
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, ey⟩ := List.mem_map.mp hb
    cases x <;> cases y <;> simp [Fact.rename] at ex ey
    exact ex.2.symm.trans ((coherent m (ex.1.trans ey.1.symm) hx hy).trans ey.2)
  · intro v t h
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp h
    cases x with
    | test => cases ex
    | tag w a =>
      cases ex
      have l := p.lower (edge hx)
      cases a <;> exact l
  · intro g v h
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp h
    cases x with
    | tag => cases ex
    | test g w =>
      cases ex
      exact p.init (v := f w) (List.mem_map_of_mem (f := Fact.rename f) hx)
  · intro v t g h a
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp h
    cases x with
    | test => cases ex
    | tag w b =>
      cases ex
      have l := p.step (edge hx) a
      cases b <;> exact l
  · exact fun h => p.spare h

theorem saturation (G : Graph V) : Saturates G ↔ ∃ f, Models f G := by
  constructor
  · rintro ⟨_,_,_,p⟩
    obtain ⟨f,m⟩ := p.solve
    exact ⟨_,(transport (fuse G) f G).mp m⟩
  · rintro ⟨_,m⟩
    exact saturate m

def Diagram (n : Nat) (t : Term) :=
  ∃ (V : Type) (env : List V) (a : V) (G : Graph V),
    Draw n env t a G ∧ Saturates (tests (.scope 0) env ++ G)

theorem pathCriterion (n : Nat) (t : Term) : Typable n t ↔ Diagram n t := by
  constructor
  · rintro ⟨Γ,a,c,h⟩
    obtain ⟨G,p,m⟩ := decorate h c
    exact ⟨Ty,Γ,a,G,p,saturate (f := id) (by simp [models_tests,m]; exact c)⟩
  · rintro ⟨V,env,a,G,p,q⟩
    obtain ⟨f,m⟩ := (saturation _).mp q
    rw [models_append, models_tests] at m
    exact ⟨_,_,m.1,p.sound m.2⟩

end FrontierResearch

namespace FrontierResearch
open Fact

/-- Forced sharing would make a single port demand incompatible labels. -/
theorem clash : ¬ Saturates [tag 0 (.box 1), tag 0 (.box 2),
    tag 1 (.atom 0), tag 2 (.atom 1)] := by
  rw [saturation]
  rintro ⟨f,m⟩
  simp [Fact.holds, Tag.read] at m
  grind

theorem cycle : ¬ Saturates [tag 0 (.fork 0 1)] := by
  rw [saturation]
  rintro ⟨f,m⟩
  simp [Fact.holds, Tag.read] at m
  have e := congrArg sizeOf m
  simp at e
  omega

theorem escape : ¬ Saturates [test (.scope 0) 0, tag 0 (.box 1), tag 1 (.ref 1)] := by
  rw [saturation]
  rintro ⟨f,m⟩
  simp [Fact.holds, Tag.read] at m
  have a := m.1
  rw [m.2.1, m.2.2] at a
  exact (Nat.lt_irrefl 1) a

theorem mergeOK : Saturates [tag 0 (.box 1), tag 0 (.box 2), test (.scope 0) 0,
    tag 1 (.ref 0)] := by
  rw [saturation]
  refine ⟨fun i => if i = 0 then .all (.ref 0) else .ref 0, ?_⟩
  simp [Fact.holds, Tag.read, Ty.ok, Guard.down, Guard.refOK]
end FrontierResearch

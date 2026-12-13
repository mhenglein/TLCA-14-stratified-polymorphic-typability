import FrontierResearch.Graph
import FrontierResearch.Scope

namespace FrontierResearch
open Fact
variable {V : Type}

/-- The first endpoint is the body, the second the unboxed side.
    Positive costs below boxes and forks rule out inspecting idle subtrees. -/
inductive Mask (u : V) : Guard → Nat → Nat → V → V → Graph V → Prop where
  | skip : Mask u g d 0 a a [test g a]
  | hit : Mask u g d 1 a u [tag a (.ref d)]
  | fork : Mask u g d i a b G → Mask u g d j c e H → max i j ≠ 0 →
      Mask u g d (forkCost i j) l r
        (tag l (.fork a c) :: tag r (.fork b e) :: (G ++ H))
  | box : Mask u g.down (d+1) i a b G → i ≠ 0 →
      Mask u g d i l r (tag l (.box a) :: tag r (.box b) :: G)

theorem Mask.read {f : V → Ty} (h : Mask u g d k a b G) (m : Models f G) :
    (∀ x, g = .fresh x → f u = .atom x → (f b).close x d = f a) ∧
    (g = .scope d → Ty.openAt (f u) d (f a) = f b ∧ (f a).level d = k) := by
  induction h with
  | skip =>
    simp only [models_cons, Fact.holds] at m
    exact ⟨fun _ e _ => Ty.noClose (e ▸ m.1), fun e => Ty.unchanged (e ▸ m.1)⟩
  | hit =>
    simp only [models_cons, Fact.holds, Tag.read] at m
    rw [m.1]
    exact ⟨fun x _ e => by simp [e, Ty.close], fun _ => by simp [Ty.openAt, Ty.level]⟩
  | fork _ _ _ i j =>
    simp only [models_cons, models_append, Fact.holds, Tag.read] at m
    rw [m.1, m.2.1]
    specialize i m.2.2.1
    specialize j m.2.2.2
    constructor
    · intro x e t
      simp [Ty.close, i.1 x e t, j.1 x e t]
    · intro e
      simp [Ty.openAt, Ty.level, (i.2 e).1, (i.2 e).2, (j.2 e).1, (j.2 e).2]
  | box _ _ i =>
    simp only [models_cons, Fact.holds, Tag.read] at m
    rw [m.1, m.2.1]
    specialize i m.2.2
    constructor
    · intro x e t
      subst_vars
      simp [Ty.close, i.1 x rfl t]
    · intro e
      subst_vars
      simp [Ty.openAt, Ty.level, (i.2 rfl).1, (i.2 rfl).2]

def Trace (u : Ty) (g : Guard) (d k : Nat) (a b : Ty) :=
  ∃ G, Mask u g d k a b G ∧ Models id G

theorem Trace.skip (h : a.ok g) : Trace u g d 0 a a :=
  ⟨_, .skip, by simp [Fact.holds, h]⟩

theorem Trace.hit : Trace u g d 1 (.ref d) u :=
  ⟨_, .hit, by simp [Fact.holds, Tag.read]⟩

theorem Trace.fork (l : Trace u g d i a b) (r : Trace u g d j c e)
    (h : max i j ≠ 0) : Trace u g d (forkCost i j) (.arr a c) (.arr b e) := by
  obtain ⟨G, p, hp⟩ := l
  obtain ⟨H, q, hq⟩ := r
  exact ⟨_, .fork p q h, by simp [Fact.holds, Tag.read, hp, hq]⟩

theorem Trace.box (p : Trace u g.down (d+1) i a b) (h : i ≠ 0) :
    Trace u g d i (.all a) (.all b) := by
  obtain ⟨G, q, hq⟩ := p
  exact ⟨_, .box q h, by simp [Fact.holds, Tag.read, hq]⟩

theorem markOpen (u a : Ty) (d : Nat) (c : a.ok (.scope (d+1))) :
    Trace u (.scope d) d (a.level d) a (Ty.openAt u d a) := by
  induction a generalizing d with
  | atom => exact .skip trivial
  | ref i =>
    by_cases e : d = i
    · subst i
      simp [Ty.level, Ty.openAt]
      exact .hit
    · change i < d+1 at c
      simp [Ty.level, Ty.openAt, e]
      exact .skip (show i < d by omega)
  | arr a b l r =>
    by_cases z : max (a.level d) (b.level d) = 0
    · have t := Ty.zero c (by simp [Ty.level, forkCost, z])
      rw [(Ty.unchanged (u := u) t).1, (Ty.unchanged (u := u) t).2]
      exact .skip t
    · exact .fork (l d c.1) (r d c.2) z
  | all a l =>
    by_cases z : a.level (d+1) = 0
    · have t := Ty.zero c z
      rw [(Ty.unchanged (u := u) t).1, (Ty.unchanged (u := u) t).2]
      exact .skip t
    · exact .box (l (d+1) c) z

theorem markClose (x : Nat) (a : Ty) (d : Nat) :
    ∃ k, Trace (.atom x) (.fresh x) d k (a.close x d) a ∧
      (k = 0 → a.ok (.fresh x)) := by
  induction a generalizing d with
  | atom y =>
    by_cases e : x = y
    · subst y
      simp [Ty.close]
      exact ⟨1, .hit, by simp⟩
    · rw [Ty.noClose (show (Ty.atom y).ok (.fresh x) from e)]
      exact ⟨0, .skip e, fun _ => e⟩
  | ref => exact ⟨0, .skip trivial, fun _ => trivial⟩
  | arr a b l r =>
    obtain ⟨i, p, f⟩ := l d
    obtain ⟨j, q, g⟩ := r d
    by_cases z : max i j = 0
    · have t : (Ty.arr a b).ok (.fresh x) := ⟨f (by omega), g (by omega)⟩
      rw [Ty.noClose t]
      exact ⟨0, .skip t, fun _ => t⟩
    · exact ⟨_, .fork p q z, by simp [forkCost, z]⟩
  | all a l =>
    obtain ⟨i, p, f⟩ := l (d+1)
    by_cases z : i = 0
    · have t : (Ty.all a).ok (.fresh x) := f z
      rw [Ty.noClose t]
      exact ⟨0, .skip t, fun _ => t⟩
    · exact ⟨_, .box p z, by simp [z]⟩
end FrontierResearch

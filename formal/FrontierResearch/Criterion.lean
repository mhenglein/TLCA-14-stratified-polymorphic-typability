import FrontierResearch.Mask

namespace FrontierResearch
open Fact
variable {V : Type}

def tests (g : Guard) (vs : List V) : Graph V := vs.map (test g)

/-- A string of path edits on a single wire. It never inspects a term. -/
inductive Wire (n : Nat) (env : List V) : V → V → Graph V → Prop where
  | stop : Wire n env a a []
  | push : Wire n env a b G → Mask u (.fresh x) 0 k c b H →
      Wire n env a v (tag u (.atom x) :: tag v (.box c) ::
        (tests (.fresh x) env ++ G ++ H))
  | pop : Wire n env a v G → Mask u (.scope 0) 0 k c b H → k ≤ n →
      Wire n env a b (test (.scope 0) u :: tag v (.box c) :: (G ++ H))

/-- Grammar on the input tree. A fork is oriented by the lambda or
    application node. Unmentioned subgraphs have no guessed shape. -/
def Draw (n : Nat) (env : List V) : Term → V → Graph V → Prop
  | .var i, b, G => ∃ a, env[i]? = some a ∧ Wire n env a b G
  | .lam t, b, G => ∃ u a v H K, Draw n (u :: env) t a H ∧ Wire n env v b K ∧
      G = test (.scope 0) u :: tag v (.fork u a) :: (H ++ K)
  | .app l r, b, G => ∃ v u w H J K, Draw n env l v H ∧ Draw n env r u J ∧
      Wire n env w b K ∧ G = tag v (.fork u w) :: (H ++ J ++ K)

/-- V supplies names only. Every drawing mentions finitely many.
    Acceptance depends only on their equality pattern. -/
def Accepts (n : Nat) (t : Term) :=
  ∃ (V : Type) (env : List V) (a : V) (G : Graph V),
    Draw n env t a G ∧ Good (tests (.scope 0) env ++ G)

theorem models_tests {f : V → Ty} : Models f (tests g env) ↔ Clean g (env.map f) := by
  simp [Models, tests, Clean, Fact.holds]

theorem Wire.sound {f : V → Ty} (w : Wire n env a b G) (m : Models f G)
    (h : Deriv n (env.map f) t (f a)) : Deriv n (env.map f) t (f b) := by
  induction w with
  | stop => exact h
  | push _ p ih =>
    simp only [models_cons, models_append, models_tests, Fact.holds, Tag.read] at m
    have e := (p.read m.2.2.2).1 _ rfl m.1
    rw [m.2.1, ← e]
    exact .gen m.2.2.1.1 (ih m.2.2.1.2)
  | pop _ p le ih =>
    simp only [models_cons, models_append, Fact.holds, Tag.read] at m
    have d := ih m.2.2.1
    rw [m.2.1] at d
    obtain ⟨e,k⟩ := (p.read m.2.2.2).2 rfl
    rw [← e]
    exact .inst d (k ▸ le) m.1

theorem Draw.sound {f : V → Ty} {env : List V} (p : Draw n env t a G)
    (m : Models f G) : Deriv n (env.map f) t (f a) := by
  induction t generalizing env a G with
  | var i =>
    obtain ⟨u, e, w⟩ := p
    exact w.sound m (.var (by simp [e]))
  | lam t ih =>
    obtain ⟨u, a, v, H, K, q, w, rfl⟩ := p
    simp only [models_cons, models_append, Fact.holds, Tag.read] at m
    apply w.sound m.2.2.2
    rw [m.2.1]
    exact .lam m.1 (ih q m.2.2.1)
  | app l r i j =>
    obtain ⟨v, u, w, H, J, K, q, s, e, rfl⟩ := p
    simp only [models_cons, models_append, Fact.holds, Tag.read] at m
    have d := i q m.2.1.1
    rw [m.1] at d
    exact e.sound m.2.2 (.app d (j s m.2.1.2))

theorem reconstruct (h : Accepts n t) : Typable n t := by
  obtain ⟨V, env, a, G, p, r, s, z, ok⟩ := h
  obtain ⟨f, m⟩ := ok.solve
  rw [models_append, models_tests] at m
  exact ⟨_, _, m.1, p.sound m.2⟩

/-- Only the last wire changes when appending edits. -/
theorem extend {Γ : List Ty} (p : Draw n Γ t a G) (m : Models id G)
    (step : ∀ {v K}, Wire n Γ v a K → Models id K →
      ∃ J, Wire n Γ v b J ∧ Models id J) :
    ∃ H, Draw n Γ t b H ∧ Models id H := by
  cases t with
  | var =>
    obtain ⟨u, e, w⟩ := p
    obtain ⟨J, w', j⟩ := step w m
    exact ⟨J, ⟨u,e,w'⟩, j⟩
  | lam =>
    obtain ⟨u, a, v, H, K, q, w, rfl⟩ := p
    simp only [models_cons, models_append] at m
    obtain ⟨J, w', j⟩ := step w m.2.2.2
    exact ⟨_, ⟨u,a,v,H,J,q,w',rfl⟩, by simp only [models_cons, models_append]; exact ⟨m.1,m.2.1,m.2.2.1,j⟩⟩
  | app =>
    obtain ⟨v, u, w, H, J, K, q, s, e, rfl⟩ := p
    simp only [models_cons, models_append] at m
    obtain ⟨L, w', j⟩ := step e m.2.2
    exact ⟨_, ⟨v,u,w,H,J,L,q,s,w',rfl⟩, by simp only [models_cons, models_append]; exact ⟨m.1,m.2.1,j⟩⟩

theorem decorate (p : Deriv n Γ t a) (c : Clean (.scope 0) Γ) :
    ∃ G, Draw n Γ t a G ∧ Models id G := by
  induction p with
  | var e => exact ⟨[], ⟨_, e, .stop⟩, models_nil⟩
  | @lam a Γ t b u _ i =>
    have cl : Clean (.scope 0) (a :: Γ) := by simp [Clean, u]; exact c
    obtain ⟨H,q,h⟩ := i cl
    exact ⟨_, ⟨a,b,.arr a b,H,[],q,.stop,rfl⟩,
      by simp [Fact.holds, Tag.read, h, show a.ok (.scope 0) from u]⟩
  | @app Γ l a b r _ _ i j =>
    obtain ⟨H,q,h⟩ := i c
    obtain ⟨J,s,e⟩ := j c
    exact ⟨_, ⟨.arr a b,a,b,H,J,[],q,s,.stop,rfl⟩, by simp [Fact.holds, Tag.read, h, e]⟩
  | @gen x Γ t a fresh _ i =>
    obtain ⟨G,q,h⟩ := i c
    obtain ⟨k,⟨H,p,m⟩,_⟩ := markClose x a 0
    apply extend q h
    intro v K w e
    exact ⟨_, .push w p, by simp [Fact.holds, Tag.read, models_tests, e, m]; exact fresh⟩
  | @inst Γ t b u a le cl i =>
    obtain ⟨G,q,h⟩ := i c
    obtain ⟨H,p,m⟩ := markOpen u b 0 (a.closed c)
    apply extend q h
    intro v K w e
    exact ⟨_, .pop w p le, by simp [Fact.holds, Tag.read, show u.ok (.scope 0) from cl, e, m]⟩

theorem characterize (n : Nat) (t : Term) : Typable n t ↔ Accepts n t := by
  refine ⟨?_, reconstruct⟩
  rintro ⟨Γ,a,c,h⟩
  obtain ⟨G,p,m⟩ := decorate h c
  exact ⟨Ty,Γ,a,G,p,extractGraph (by simp [models_tests, m]; exact c)⟩

end FrontierResearch

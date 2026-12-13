import FrontierResearch.Alphabet

namespace FrontierResearch
open Fact
variable {V : Type} {G : Graph V}

/-- A nonempty downward path. Each step may end in a balanced match. -/
inductive Down (G : Graph V) : V → V → Prop where
  | one : Edge G a b → Forced G b c → Down G a c
  | more : Edge G a b → Forced G b c → Down G c d → Down G a d

/-- Read a test on the original links, crossing matches in either direction. -/
inductive Follow (G : Graph V) : Guard → V → Prop where
  | start : test g v ∈ G → Follow G g v
  | jump : Follow G g v → Forced G v w → Follow G g w
  | left : Follow G g v → tag v (.fork l r) ∈ G → Follow G g l
  | right : Follow G g v → tag v (.fork l r) ∈ G → Follow G g r
  | unary : Follow G g v → tag v (.box c) ∈ G → Follow G g.down c

/-- The four failures use only the links. No representatives or ranks. -/
inductive Blocked (G : Graph V) : Prop where
  | clash : tag v a ∈ G → Forced G v w → tag w b ∈ G →
      a.rename (fun _ => ()) ≠ b.rename (fun _ => ()) → Blocked G
  | cycle : Down G v v → Blocked G
  | colour : Follow G (.fresh x) v → tag v (.atom x) ∈ G → Blocked G
  | escape : Follow G (.scope d) v → tag v (.ref i) ∈ G → d ≤ i → Blocked G

theorem Edge.shrinks (e : Edge G a b) (h : Models f G) : sizeOf (f b) < sizeOf (f a) := by
  cases e with
  | left t | right t | unary t =>
    have i := h _ t
    simp only [Fact.holds,Tag.read] at i
    rw [i]; simp <;> omega

theorem Down.shrinks (p : Down G a b) (h : Models f G) : sizeOf (f b) < sizeOf (f a) := by
  induction p with
  | one e m => rw [← m.agree h]; exact e.shrinks h
  | more e m _ i => rw [← m.agree h] at i; exact Nat.lt_trans i (e.shrinks h)

theorem Follow.ok (p : Follow G g a) (h : Models f G) : (f a).ok g := by
  induction p with
  | start e => exact h _ e
  | jump _ m i => rwa [← m.agree h]
  | left _ t i | right _ t i | unary _ t i =>
    have eq := h _ t
    simp only [Fact.holds,Tag.read] at eq
    rw [eq] at i
    first | exact i.1 | exact i.2 | exact i

theorem Blocked.reject (p : Blocked G) (h : Models f G) : False := by
  cases p with
  | @clash v a w b e m t ne =>
    have l := h _ e
    have r := h _ t
    simp only [Fact.holds] at l r
    have k := (l.symm.trans (m.agree h)).trans r
    apply ne
    cases a <;> cases b <;> simp_all only [Tag.read,Tag.rename,Ty.atom.injEq,
      Ty.ref.injEq, reduceCtorEq]
  | cycle d => exact Nat.lt_irrefl _ (d.shrinks h)
  | colour q e =>
    have t := q.ok h
    have x := h _ e
    simp only [Fact.holds,Tag.read] at x
    rw [x] at t
    exact t rfl
  | escape q e le =>
    have t := q.ok h
    have x := h _ e
    simp only [Fact.holds,Tag.read] at x
    rw [x] at t
    exact Nat.not_lt_of_ge le t

abbrev merged (G : Graph V) := G.map (Fact.rename (fuse G))

theorem liftTag (t : tag q a ∈ merged G) :
    ∃ x b, tag x b ∈ G ∧ fuse G x = q ∧ b.rename (fuse G) = a := by
  obtain ⟨e,h,u⟩ := List.mem_map.mp t
  cases e with
  | tag x b =>
    simp only [Fact.rename,tag.injEq] at u
    exact ⟨_,_,h,u⟩
  | test => contradiction

theorem liftEdge (e : Edge (merged G) q r) :
    ∃ a b, Edge G a b ∧ fuse G a = q ∧ fuse G b = r := by
  cases e with
  | left t | right t | unary t =>
    obtain ⟨a,b,h,p,k⟩ := liftTag t
    cases b <;> cases k
    first | exact ⟨_,_,.left h,p,rfl⟩ | exact ⟨_,_,.right h,p,rfl⟩ | exact ⟨_,_,.unary h,p,rfl⟩

theorem liftTest (p : Carries (merged G) g q) :
    ∀ x, fuse G x = q → Follow G g x := by
  induction p with
  | start t =>
    obtain ⟨v,h,u⟩ := List.mem_map.mp t
    cases v with
    | tag => contradiction
    | test s a =>
      cases u
      exact fun x e => .jump (.start h) (Quotient.exact e.symm)
  | left _ t i | right _ t i | unary _ t i =>
    obtain ⟨a,b,h,e,k⟩ := liftTag t
    cases b <;> cases k
    intro x ex
    first
    | exact .jump (.left (i a e) h) (Quotient.exact ex.symm)
    | exact .jump (.right (i a e) h) (Quotient.exact ex.symm)
    | exact .jump (.unary (i a e) h) (Quotient.exact ex.symm)

/-- Lift a putative long walk to distinct starting points in the original
link list. A repetition would close a nonempty path with a balanced jump. -/
theorem liftWalk (w : Walk (merged G) q k) (p : ¬ Blocked G) :
    ∃ L : List V, L.Nodup ∧ L ⊆ G.map source ∧ L.length = k ∧
      ∀ x ∈ L, ∃ a, fuse G a = q ∧ (a = x ∨ Down G a x) := by
  induction w with
  | stop => exact ⟨[],by simp⟩
  | step e _ i =>
    obtain ⟨a,b,ab,ha,hb⟩ := liftEdge e
    obtain ⟨L,d,g,l,j⟩ := i
    have reach : ∀ x ∈ L, Down G a x := by
      intro x hx
      obtain ⟨v,f,t⟩ := j x hx
      have m : Forced G b v := Quotient.exact (hb.trans f.symm)
      rcases t with rfl | r
      · exact .one ab m
      · exact .more ab m r
    refine ⟨a :: L,List.nodup_cons.mpr ⟨fun h => p (.cycle (reach a h)),d⟩,?_,by simp [l],?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ab.parent
      · exact g h
    · intro x hx
      refine ⟨a,ha,?_⟩
      rcases List.mem_cons.mp hx with rfl | h
      · exact .inl rfl
      · exact .inr (reach x h)

theorem direct (G : Graph V) : clear G ↔ ¬ Blocked G := by
  constructor
  · intro q h
    obtain ⟨_,m⟩ := (saturation G).mp ((walkCriterion _).mpr q)
    exact h.reject m
  · intro p h
    cases h with
    | loop w =>
      obtain ⟨_,d,j,l,_⟩ := liftWalk w p
      have z := d.length_le_of_subset j
      simp [l] at z; omega
    | colour q t =>
      obtain ⟨a,b,e,i,k⟩ := liftTag t
      cases b <;> cases k
      exact p (.colour (liftTest q a i) e)
    | escape q t le =>
      obtain ⟨a,b,e,i,k⟩ := liftTag t
      cases b <;> cases k
      exact p (.escape (liftTest q a i) e le)
    | clash l r ne =>
      obtain ⟨a,b,e,i,rfl⟩ := liftTag l
      obtain ⟨c,d,f,j,rfl⟩ := liftTag r
      have m : Forced G a c := Quotient.exact (i.trans j.symm)
      have eq : b.rename (fun _ => ()) = d.rename (fun _ => ()) :=
        Classical.byContradiction fun bad => p (.clash e m f bad)
      apply ne
      cases b <;> cases d <;> simp only [Tag.rename,Tag.atom.injEq,Tag.ref.injEq,reduceCtorEq] at eq ⊢
      all_goals try contradiction
      all_goals try exact eq
      · exact congr (congrArg Tag.fork (Quotient.sound (Forced.left m e f)))
          (Quotient.sound (Forced.right m e f))
      · exact congrArg Tag.box (Quotient.sound (Forced.child m e f))

end FrontierResearch

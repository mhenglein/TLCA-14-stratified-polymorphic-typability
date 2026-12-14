import FrontierResearch.SpanTable

namespace FrontierResearch.Span

abbrev Graph (m : Nat) := Fin m → Fin m → Nat → Prop

/-- A first input returns slot j after e unused parameters.
The edge carries the arity of the receiver plus this delay. -/
inductive Tree.Link (k : Nat) : Tree m → Fin m → Fin m → Nat → Prop where
  | call {f a : Tree m} : (f.result k).2 = 0 →
      Link k (.join f a) (f.result k).1 (a.result k).1 ((a.result k).2 + (k+1))
  | fn : Link k f i j d → Link k (.join f a) i j d
  | arg : Link k a i j d → Link k (.join f a) i j d
  | later : Link k t i j d → Link k (.later t) i j d

theorem Tree.Link.count {h : Fin m → Nat} {t : Tree m} (e : Link k t i j d)
    (q : t.Fits k h) : h i = h j + d := by
  induction e with
  | call l =>
    have v := q.2.2 l
    simp only [lengthAt,l,Nat.add_zero,Nat.add_assoc] at v
    exact v
  | fn _ ih => exact ih q.1
  | arg _ ih => exact ih q.2.1
  | later _ ih => exact ih q

theorem Tree.ofLinks {h : Fin m → Nat} {t : Tree m}
    (e : ∀ i j d, Link k t i j d → h i = h j + d) : t.Fits k h := by
  induction t with
  | slot => trivial
  | later _ ih => exact ih (fun i j d p => e i j d (.later p))
  | join f a x y =>
    refine ⟨x (fun i j d p => e i j d (.fn p)),y (fun i j d p => e i j d (.arg p)),?_⟩
    intro z
    simpa only [lengthAt,z,Nat.add_zero,Nat.add_assoc] using e _ _ _ (.call z)

def graph (k : Nat) (ts : List (Tree m)) : Graph m :=
  fun i j d => ∃ t ∈ ts, t.Link k i j d

inductive Walk (g : Graph m) : Fin m → Fin m → Int → Prop where
  | stay : Walk g i i 0
  | edge : g i j d → Walk g i j d
  | rev : Walk g i j d → Walk g j i (-d)
  | join : Walk g i j d → Walk g j l e → Walk g i l (d+e)

def Quiet (g : Graph m) := ∀ i d, Walk g i i d → d = 0

theorem Walk.count {g : Graph m} {h : Fin m → Nat}
    (q : ∀ i j a, g i j a → h i = h j + a)
    (w : Walk g i j d) : (h i : Int) = h j + d := by
  induction w with
  | stay => simp
  | edge p => have := q _ _ _ p; omega
  | rev _ ih => omega
  | join _ _ a b => omega

theorem Pass.quiet (p : Pass k ts) : Quiet (graph k ts) := by
  obtain ⟨h,_,v⟩ := p
  intro i d w
  have q := w.count (h := h) fun _ _ _ ⟨_,e,l⟩ => l.count (v _ e)
  omega

/-- The same walk test applies even when the sites occur in
different reducts of one arbitrary body. -/
def visible (m k : Nat) (u : Term) : Graph m :=
  fun i j d => ∃ v r t, Steps r u v ∧ Site t 0 v ∧ Tree.Link k t i j d

theorem necessary (l : n ≤ k+1) (d : Typable n f) (s : Steps j f v)
    (b : Inside (block m k u) v) : Quiet (visible m k u) := by
  obtain ⟨h,_,p⟩ := observed l d s b
  intro i e w
  have q := w.count (h := h) fun _ _ _ ⟨_,_,_,r,t,x⟩ => x.count (p r t)
  omega

end FrontierResearch.Span

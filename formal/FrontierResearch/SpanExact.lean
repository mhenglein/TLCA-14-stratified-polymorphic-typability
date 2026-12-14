import FrontierResearch.SpanRank

namespace FrontierResearch.Span

/-- A skipped input creates a possible extra demand if a walk
places a projection at that same position. Require that another
walk already certifies the corresponding equation. -/
def Tree.Covered (k : Nat) (g : Graph m) : Tree m → Prop
  | .slot _ => True
  | .later t => Covered k g t
  | .join f a => Covered k g f ∧ Covered k g a ∧
      (0 < (f.result k).2 → ∀ i, Walk g i (f.result k).1 (f.result k).2 →
        Walk g i (a.result k).1 ((a.result k).2 + (k+1) : Nat))

def Tree.bound (k : Nat) : Tree m → Nat
  | .slot _ => 0
  | .later t => t.bound k
  | .join f a => (f.result k).2 + f.bound k + a.bound k

def limit (k : Nat) (ts : List (Tree m)) := (ts.map (Tree.bound k)).sum

theorem Tree.enough {g : Graph m} {h : Fin m → Nat} {t : Tree m}
    (edges : ∀ i j d, g i j d → h i = h j + d)
    (sep : ∀ i j d, d ≤ b → h i = h j + d → Walk g i j d)
    (p : t.bound k ≤ b) (v : t.Covered k g) (q : t.Fits k h) : t.Enough k h := by
  induction t with
  | slot => trivial
  | later _ ih => exact ih p v q
  | join f a x y =>
    rw [bound] at p
    refine ⟨x (by omega) v.1 q.1,y (by omega) v.2.1 q.2.1,?_⟩
    rintro ⟨i,u⟩
    by_cases z : (f.result k).2 = 0
    · exact q.2.2 z
    have w := sep i _ (f.result k).2 (by omega) u
    have l := (v.2.2 (by omega) i w).count edges
    rw [lengthAt] at u
    rw [lengthAt,lengthAt]
    omega

theorem oneBound {t : Tree m} (e : t ∈ ts) (k : Nat) : t.bound k ≤ limit k ts := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    have eq : limit k (a :: ts) = a.bound k + limit k ts := by simp [limit]
    rw [eq]
    rcases List.mem_cons.mp e with rfl | w
    · omega
    · exact Nat.le_trans (ih w) (Nat.le_add_left _ _)

theorem sufficient (q : Quiet (graph k ts))
    (c : ∀ t ∈ ts, t.Covered k (graph k ts)) : Ready k ts := by
  obtain ⟨h,p,e,v⟩ := lengths q k (limit k ts)
  refine ⟨h,p,?_⟩
  intro t w
  apply Tree.enough e v _ (c t w)
  · exact Tree.ofLinks fun i j d z => e i j d ⟨t,w,z⟩
  · exact oneBound w _

theorem exact (pos : 2 ≤ n) (c : ∀ t ∈ ts, Tree.Covered k (graph k ts) t) :
    Typable n (program k ts) ↔ k+2 ≤ n ∨ Quiet (graph k ts) := by
  constructor
  · intro d
    by_cases le : n ≤ k+1
    · exact .inr (lower le d).quiet
    · exact .inl (by omega)
  · exact fun p => upper pos (p.imp_right fun q => sufficient q c)

/-- Nested first inputs allow any number of unused parameters
between successive calls. No upper bound on nesting or on reuse. -/
inductive Tree.Nested : Tree m → Prop where
  | slot : Nested (.slot i)
  | later : Nested t → Nested (.later t)
  | take : Nested t → Nested (.join (.slot i) t)

theorem Tree.Nested.covered {t : Tree m} (p : t.Nested) (k) (g : Graph m) :
    t.Covered k g := by
  induction p with
  | slot => trivial
  | later _ ih => exact ih
  | take _ ih => exact ⟨True.intro,ih,fun z => (Nat.lt_irrefl 0 z).elim⟩

theorem nested (pos : 2 ≤ n) (nest : ∀ t ∈ ts, Tree.Nested t) :
    Typable n (program k ts) ↔ k+2 ≤ n ∨ Quiet (graph k ts) :=
  exact pos fun t e => (nest t e).covered _ _

end FrontierResearch.Span

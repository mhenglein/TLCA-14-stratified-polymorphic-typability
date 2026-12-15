import FrontierResearch.OverlayLaws
import FrontierResearch.JointSupplyShortStep

namespace FrontierResearch.Overlay
open Term Ty Only JointSupply

def row (ts : List Term) : Term := .lam (ts.foldr (fun t f => .app f t.shift) (.var 0))

/-- At any cut of m pending binders, meet whole branches before passing
the common arguments. The leaves need not share a row length. -/
inductive Tree (n : Nat) : Nat → Term → List Term → Prop where
  | leaf : Tree n 0 (row ts) ts
  | check : Tree n 0 t ts → Tree n 0 (guardTerm t u) (u::ts)
  | bind : Tree n m t ts → Tree n (m+1) (.lam t) ts
  | join : n ≤ k+1 → Tree n m t ts → Tree n m u us →
      Tree n m (gate k t u) (ts ++ us)

theorem Tree.single (n m : Nat) (ts) : Tree n m (wrap m (row ts)) ts := by
  induction m with
  | zero => exact .leaf
  | succ _ ih => exact .bind ih

theorem descend (pos : 2 ≤ n) (le : n ≤ k+1) (m : Nat) :
    Equal n (gate k (wrap m t) (wrap m u)) (wrap m (gate k t u)) := by
  induction m with
  | zero => exact fun _ _ _ _ => Iff.rfl
  | succ m ih => exact (lambda pos le).trans (ih.frame (.lam .hole))

def Wants (n : Nat) (Γ : List Ty) (ts : List Term) :=
  ∀ t ∈ ts, ∃ a, Deriv n Γ t a

theorem buildRow (pos : 2 ≤ n) (c : Clean (.scope 0) Γ) (w : Wants n Γ ts) :
    Deriv n Γ (row ts) (.arr bottom bottom) := by
  have cl : Closed bottom := Nat.zero_lt_one
  apply Deriv.lam cl
  induction ts with
  | nil => exact .var rfl
  | cons t ts ih =>
    obtain ⟨⟨_,x⟩,h⟩ := List.forall_mem_cons.mp w
    exact .app (fromLeaf (ih h) (by omega) ⟨x.closed c,cl⟩) (x.shift c)

def Collects (n : Nat) (t : Term) (ts : List Term) :=
  ∀ ⦃Γ⦄, Ready n Γ →
    (∀ ⦃a⦄, Trim n a → Deriv n Γ t a → Wants n Γ ts) ∧
    (Wants n Γ ts → Deriv n Γ t (.arr bottom bottom))

theorem collectRow (pos : 2 ≤ n) (ts : List Term) : Collects n (row ts) ts := by
  intro Γ c
  refine ⟨?_,buildRow pos c.clean⟩
  intro a m d t h
  obtain ⟨_,w⟩ := again c m d
  obtain ⟨_,_,j⟩ := Overlap.seen (member h) w
  exact ⟨_,j.forget⟩

theorem Tree.fuse (pos : 2 ≤ n) (h : Tree n m t ts) :
    ∃ b, Equal n t (wrap m b) ∧ Collects n b ts := by
  induction h with
  | leaf => exact ⟨_,fun _ _ _ _ => Iff.rfl,collectRow pos _⟩
  | bind _ ih =>
    obtain ⟨b,e,w⟩ := ih
    exact ⟨b,e.frame (.lam .hole),w⟩
  | @check t ts u _ ih =>
    obtain ⟨b,e,w⟩ := ih
    refine ⟨guardTerm b u,?_,?_⟩
    · intro Γ a c m
      change Deriv _ _ _ _ ↔ Deriv _ _ (guardTerm b u) _
      rw [guardIff c m,guardIff c m,e c m,wrap]
    · intro Γ c
      constructor
      · intro a m d
        obtain ⟨x,y⟩ := (guardIff c m).mp d
        exact List.forall_mem_cons.mpr ⟨y,(w c).1 m x⟩
      · intro r
        obtain ⟨⟨_,x⟩,y⟩ := List.forall_mem_cons.mp r
        exact keep c.clean ((w c).2 y) x
  | @join k m t ts u us le _ _ l r =>
    obtain ⟨b,e,w⟩ := l
    obtain ⟨f,g,z⟩ := r
    refine ⟨gate k b f,(congr pos le e g).trans (descend pos le m),?_⟩
    intro Γ c
    constructor
    · intro a m d
      obtain ⟨x,y⟩ := (gateIff pos le c m).mp d
      exact List.forall_mem_append.mpr ⟨(w c).1 m x,(z c).1 m y⟩
    · intro d
      obtain ⟨x,y⟩ := List.forall_mem_append.mp d
      exact share pos k c.clean ((w c).2 x) ((z c).2 y)

theorem changeRow (x : Collects n b ts) (y : Collects n f ts)
    (h : Typable n (Overlap.block m u b)) : Typable n (Overlap.block m u f) := by
  obtain ⟨_,_,_,_,v,w⟩ := Overlap.unpack h
  have c : Ready n _ := ⟨v.allClean,v.allTrim⟩
  exact v.pack ((y c).2 ((x c).1 (w.trim c.trim) w.forget))

/-- The suppliers can be arbitrary open terms. No independence assumption. -/
theorem Tree.flatten (pos : 2 ≤ n) (h : Tree n m t ts) (u : Nat → Term) :
    Typable n (Word.give m t u) ↔ Typable n (Overlap.block m u (row ts)) := by
  obtain ⟨b,e,w⟩ := h.fuse pos
  exact (Short.giveSame e.same m u .hole).trans
    ⟨changeRow w (collectRow pos ts),changeRow (collectRow pos ts) w⟩

theorem Tree.graph {r : Nat → Nat} (pos : 2 ≤ n) (h : Tree n m t ts)
    (d : Compiled (n-2) m ts es) (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n (Word.give m t (fun i => first (r i))) ↔ test n r es :=
  (h.flatten pos _).trans (direct d pos l)

end FrontierResearch.Overlay

import FrontierResearch.OverlayPaths
import FrontierResearch.JointSupplySharpExact

namespace FrontierResearch.Overlay
open Term Ty Relay Only JointSupply

/-- Split only under a designated slot. In contrast, a discarded
subterm imposes an independent result requirement in the same scope. -/
inductive Expand (n m : Nat) : List Term → List Term → Prop where
  | done : Expand n m [] []
  | keep : Expand n m ts us → Expand n m (t::ts) (t::us)
  | check : Expand n m (t::u::ts) us → Expand n m (guardTerm t u::ts) us
  | fork : i < m → Paths n m t vs → Expand n m ts us →
      Expand n m (useAt i t::ts) (vs.map (useAt i) ++ us)

theorem Expand.same (pos : 2 ≤ n) (z : Expand n m ts us) (c : Ready n Γ) (h : Locks n m Γ) :
    Wants n Γ ts ↔ Wants n Γ us := by
  induction z with
  | done => rfl
  | keep _ ih =>
    unfold Wants at *
    rw [List.forall_mem_cons,List.forall_mem_cons,ih]
  | fork l q _ ih =>
    have y := q.calls pos c h l
    unfold Wants at *
    rw [List.forall_mem_cons,List.forall_mem_append,ih,y]
  | check _ ih =>
    refine Iff.trans ?_ ih
    unfold Wants
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨⟨a,d⟩,w⟩
      obtain ⟨_,p⟩ := normalize d c.clean
      have v := p.replace (σ := fun i => .atom i.pred) (fun _ => ⟨True.intro,True.intro⟩)
      rw [Overlap.undoEnv c.trim] at v
      obtain ⟨⟨_,f⟩,_,_,x⟩ := SmallCalls.drop v c.clean
      exact ⟨⟨_,f.forget⟩,⟨_,x.forget⟩,w⟩
    · rintro ⟨⟨_,x⟩,⟨_,y⟩,w⟩
      exact ⟨⟨_,Overlay.keep c.clean x y⟩,w⟩

theorem exchange (pos : 2 ≤ n) (e : Expand n m ts us)
    (l : ∀ i, i < m → Difference.Long n (v i)) :
    Typable n (Overlap.block m v (row ts)) ↔ Typable n (Overlap.block m v (row us)) := by
  have aux : ∀ ⦃Γ a⦄, Overlap.Inputs n m v Γ a →
      (Wants n (Word.env m a Γ) ts ↔ Wants n (Word.env m a Γ) us) := by
    intro Γ a x
    exact e.same pos ⟨x.allClean,x.allTrim⟩
      (fun i h => ⟨_,Word.lookup h,x.lock h (l i h)⟩)
  constructor
  · intro d
    obtain ⟨_,_,_,_,x,w⟩ := Overlap.unpack d
    exact x.pack (buildRow pos x.allClean ((aux x).mp
      ((collectRow pos _ ⟨x.allClean,x.allTrim⟩).1 (w.trim x.allTrim) w.forget)))
  · intro d
    obtain ⟨_,_,_,_,x,w⟩ := Overlap.unpack d
    exact x.pack (buildRow pos x.allClean ((aux x).mpr
      ((collectRow pos _ ⟨x.allClean,x.allTrim⟩).1 (w.trim x.allTrim) w.forget)))

inductive Prep (n : Nat) : Term → Term → Prop where
  | same : Prep n t t
  | short : Short.Steps n t u → Prep n u v → Prep n t v
  | inline (f : Context) : SmallCalls.guarded k 0 0 t → k+2 ≤ n →
      Prep n (f.fill (SmallCalls.rewrite k 0 Nat.pred t)) v →
      Prep n (f.fill (.app (.lam t) (first k))) v
  | release (f : Context) : k+2 ≤ n → Prep n (f.fill (guardTerm t u)) v →
      Prep n (f.fill (gate k t u)) v

theorem Prep.sound (p : Prep n t u) : SameAt n t u := by
  induction p with
  | same => exact .refl _
  | short s _ ih => exact s.same.trans ih
  | inline f g h _ ih => exact ((SmallCalls.guardedExact g h).inside f).trans ih
  | release f h _ ih => exact ((Overlay.release h).same.inside f).trans ih

theorem graph {r : Nat → Nat} (pos : 2 ≤ n)
    (s : Prep n w (Word.give m t (fun i => first (r i)))) (b : Tree n m t ts)
    (e : Expand n m ts us) (d : Compiled (n-2) m us es) (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n w ↔ test n r es := by
  have z : ∀ i, i < m → Difference.Long n (first (r i)) :=
    fun i h => ⟨_,0,l i h,.nil⟩
  exact (s.sound .hole).trans ((b.flatten pos _).trans
    ((exchange pos e z).trans (direct d pos l)))

end FrontierResearch.Overlay

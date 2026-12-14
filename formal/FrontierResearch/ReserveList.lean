import FrontierResearch.ReserveSite

namespace FrontierResearch.Reserve
open Span Span.Tree Reveal Term

/-- The collector is a fresh, never supplied head. Reductions can
take place independently in any of its entries. -/
inductive Display (k : Nat) (h : Fin m → Nat) : Term → Prop where
  | start : Display k h (.var 0)
  | add : Display k h t → Good k h w d → Plug k 1 w u → Display k h (.app t u)

theorem displayed {h : Fin m → Nat} {ts : List (Tree m)}
    (g : ∀ t ∈ ts, ∃ d, Good k h t d) : Display k h (collect ts) := by
  induction ts with
  | nil => exact .start
  | cons t ts ih =>
    obtain ⟨_,p⟩ := g t List.mem_cons_self
    exact .add (ih (fun _ e => g _ (List.mem_cons_of_mem _ e))) p .keep

theorem displayStep (v : Display k h t) (b : Beta t p u) : Display k h u := by
  induction v generalizing p u with
  | start => cases b
  | add r q x ih =>
    cases b with
    | root => cases r
    | fn s => exact .add (ih s) q x
    | arg s =>
      obtain ⟨_,_,g,z⟩ := remains q x (.cons s .nil)
      exact .add r g z

theorem outside {h : Fin m → Nat} {a : Tree m} (v : Display k h t) :
    t ≠ a.term 1 := by
  induction v generalizing a with
  | start => intro e; cases a <;> cases e
  | add _ _ _ ih =>
    intro e
    cases a with
    | join => exact ih (Term.app.inj e).1
    | _ => cases e

theorem entry (v : Display k h t) (s : Site a 1 t) : ∃ j, Good k h a j := by
  induction v with
  | start => cases s with | here e => exact (outside (h := h) (k := k) .start e).elim
  | add v p q ih =>
    cases s with
    | here e => exact (outside (.add v p q) e).elim
    | fn r => exact ih r
    | arg r => exact localGood p q r

theorem initial (v : Display k h t) (z : Steps j (.lam t) u) (s : Site a 0 u) :
    ∃ d, Good k h a d := by
  generalize e : Term.lam t = b at z
  induction z generalizing t with
  | nil =>
    cases e
    cases s with
    | here e =>
      cases a with
      | later => exact (outside v (Term.lam.inj e)).elim
      | _ => cases e
    | under y => exact entry v y
  | cons b _ ih =>
    cases e
    cases b with
    | body r => exact ih (displayStep v r) s rfl

theorem allGood (v : Display k h t) (q : Closure k (.lam t) a) :
    ∃ d, Good k h a d := by
  induction q with
  | see z s => exact initial v z s
  | reveal _ p z s ih =>
    obtain ⟨_,g⟩ := ih
    obtain ⟨_,_,w,y⟩ := remains g p z
    exact localGood w y s
  | copy _ _ f r x y =>
    obtain ⟨_,g⟩ := x
    obtain ⟨_,p⟩ := y
    obtain ⟨⟨_,w⟩,e⟩ := donor g f
    exact ⟨_,(copy p r w e).1⟩

theorem balanced {h : Fin m → Nat} {ts : List (Tree m)}
    (g : ∀ t ∈ ts, ∃ d, Good k h t d) :
    Span.Quiet (graphOf m k (.lam (collect ts))) := by
  intro i e w
  have z := w.count (h := h) fun _ _ _ ⟨_,q,y⟩ => by
    obtain ⟨_,p⟩ := allGood (displayed g) q
    exact y.count (counts p).1
  omega

end FrontierResearch.Reserve

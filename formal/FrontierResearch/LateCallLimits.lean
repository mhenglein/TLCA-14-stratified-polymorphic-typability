import FrontierResearch.LateCallControls

namespace FrontierResearch.LateCall
open Span Span.Tree Reserve SpineBound

theorem designated {ts : List (Tree m)} {f : Fin m → Tree m}
    (s : ∀ t ∈ ts, Reveal.Fixed f t) (w : At ts t) : Reveal.Fixed f t := by
  induction w with
  | entry e => exact s _ e
  | fn _ ih => exact ih.1
  | arg _ ih => exact ih.2.1
  | under _ ih => exact ih

theorem absent {ts : List (Tree m)} {f : Fin m → Tree m}
    (s : ∀ t ∈ ts, Reveal.Fixed f t) (h : 0 < d) : ¬Pair ts y d x := by
  rintro ⟨r,u,w⟩
  have a := (designated s u).2.2 r rfl
  have b := (designated s w).2.2 r rfl
  have eq := a.trans b.symm
  cases d with
  | zero => contradiction
  | succ d => cases eq

/-- The computed operator from C097 never supplies an explicit
pair. All the extra edges are therefore absent. -/
theorem missed (pos : 2 ≤ n) (le : n ≤ k+1) :
    Span.Quiet (edges n k (Reveal.tests k)) ∧
    ¬LateCall.Covered n k (Reveal.tests k) ∧
    ¬Typable n (program k (Reveal.tests k)) := by
  have a : ∀ t ∈ Reveal.tests k, Reveal.Fixed Reveal.choice t ∧ t.Fits k (Reveal.height k) := by
    simpa [Reveal.tests] using And.intro (Reveal.hiddenFits k) (Reveal.waitingFits k)
  have z : Span.Quiet (edges n k (Reveal.tests k)) := by
    intro i d w
    have e : ∀ i j b, edges n k (Reveal.tests k) i j b →
        Reveal.height k i = Reveal.height k j + b := by
      rintro i j b ⟨t,g,l⟩
      cases g with
      | old h => exact l.count (a _ h).2
      | send _ _ _ p => exact (absent (f := Reveal.choice) (fun t e => (a t e).1) (by omega) p).elim
    have := w.count e
    omega
  have fail : ¬Typable n (program k (Reveal.tests k)) := by
    intro d
    have := (Reveal.separation k pos).2.2.mp d
    omega
  exact ⟨z,fun c => fail ((LateCall.exact pos c).mpr (.inr z)),fail⟩

def alone (q : Nat) := [Tree.join (front q q) (.slot (low q))]

theorem uniform (q i : Nat) :
    Reveal.Fixed (fun _ => pad q (.slot (low q))) (front q i) := by
  have b (j : Nat) : Reveal.Fixed (fun _ => pad q (.slot (low q))) (pad j (.slot (low q))) := by
    induction j with
    | zero => trivial
    | succ j ih => exact ih
  induction i with
  | zero => trivial
  | succ i ih =>
    refine ⟨ih,b _,?_⟩
    intro x e
    cases i with
    | zero => rfl
    | succ i => cases e

/-- Omitting all headers from the positive example preserves
membership while invalidating coverage, at any requested order. -/
theorem unanswered (pos : 2 ≤ n) (l : n ≤ q+1) (k) :
    ¬LateCall.Covered n k (alone q) ∧ Typable n (program k (alone q)) := by
  constructor
  · intro c
    have a : ∀ t ∈ alone q, Reveal.Fixed (fun _ => pad q (.slot (low q))) t := by
      intro t h
      rw [List.mem_singleton.mp h]
      refine ⟨uniform q q,True.intro,?_⟩
      intro x e
      cases q with
      | zero => omega
      | succ q => cases e
    have e := path q q 0
    rw [Nat.zero_add] at e
    obtain ⟨x,w⟩ := c _ _ _ _ (.entry List.mem_cons_self) e l (by rw [lastSkipped k (by omega)]; omega)
    exact absent a (by omega) w
  · by_cases le : n ≤ k+1
    · apply realize pos le (high k q)
      intro t h
      rw [List.mem_singleton.mp h]
      exact lastLow k n q
    · exact upper pos (.inl (by omega))

end FrontierResearch.LateCall

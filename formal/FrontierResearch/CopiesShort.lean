import FrontierResearch.CopiesChainSize
import FrontierResearch.CopiesChainClosed
import FrontierResearch.UniversalLimit

namespace FrontierResearch.Copies
open Ty Term Overlay

open Binding

theorem splitSize (t : Term) (i : Nat) : size (Hide.splitAtVar i t) ≤ 3 * size t := by
  induction t generalizing i with
  | var => simp [Hide.splitAtVar,size]
  | lam u ih =>
    simp only [Hide.splitAtVar,size]
    have := ih (i+1)
    omega
  | app u v l r =>
    simp only [Hide.splitAtVar,size]
    have := l i
    have := r i
    omega

theorem payloadSize (h : Scoped 0 t) : size (Hide.payload t) ≤ 3 * size t + 5 := by
  have z : slots t = 0 := Nat.eq_zero_of_le_zero ((Hide.scopedIff _).mp h)
  simp only [Hide.payload,size,Hide.closeSlots,z,wrap]
  have := splitSize t 2
  omega

theorem hideSize (k : Nat) (h : Scoped 0 t) :
    size (Hide.hide k t) ≤ 3 * size t + 21 + 4*k := by
  have l := payloadSize h
  simp only [Hide.hide,Hide.box,Hide.body,size,firstSize,trailSize,Hide.dummy,ident]
  omega

theorem receiverSize (n : Nat) (h : Scoped 0 t) :
    size (.app Universal.receiver (Universal.code n t)) ≤ 6 * size t + 50 := by
  have l := payloadSize h
  unfold Universal.code Universal.item
  split <;>
    simp only [Universal.receiver,Universal.call,Universal.last,Universal.high,Universal.pair,
      Universal.send,Universal.low,Universal.active,Term.discard,shift,size,renSize,firstSize,
      trailSize,ident] <;> omega

/-- One initial redex, uniformly short computations and order-one
proper reducts. The reduction to this promise still has linear size. -/
theorem shortGraph (n : Nat) (pos : 2 ≤ n) (es : List (Fin m × Fin m)) :
    let t := threeTerm n es
    let u := Hide.hide (n-1) t
    Hide.Short (n-1) u ∧ (∀ j v, Steps (j+1) u v → Typable 1 v) ∧
    size u ≤ 3 * size t + 21 + 4*(n-1) ∧ (Typable n u ↔ ThreeColourable es) := by
  obtain ⟨q,r,d⟩ := Hide.spectrum (n-1) (threeTerm n es)
  exact ⟨q,r,hideSize _ (threeClosed _ _),
    (d n pos).trans ((or_iff_left (by omega)).trans (threeExact n pos _))⟩

/-- Independently, the left normal form can be fixed before n is given. -/
theorem receiverGraph (n : Nat) (pos : 2 ≤ n) (es : List (Fin m × Fin m)) :
    let t := threeTerm n es
    let f := Universal.receiver
    let v := Universal.code n t
    (Scoped 0 f ∧ Final f) ∧ (Scoped 0 v ∧ Final v) ∧
    size (.app f v) ≤ 6 * size t + 50 ∧
    (Typable n (.app f v) ↔ ThreeColourable es) :=
  ⟨Universal.form,Universal.image _ _,receiverSize _ (threeClosed _ _),
    (Universal.universal pos _).trans (threeExact n pos es)⟩

end FrontierResearch.Copies

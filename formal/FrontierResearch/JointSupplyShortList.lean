import FrontierResearch.JointSupplyShortStep

namespace FrontierResearch.JointSupply.Short
open Term Only Relay Shell

def Inj (ρ : Nat → Nat) := ∀ ⦃i j⦄, ρ i = ρ j → i = j

theorem Inj.lift (h : Inj ρ) : Inj (liftIndex ρ) := by
  intro i j e
  cases i <;> cases j <;> simp only [liftIndex,Nat.succ.injEq] at e ⊢
  · cases e
  · cases e
  · exact h e

theorem holdRen (j) (u : Term) (ρ) : (hold j u).ren ρ = hold j (u.ren ρ) := by
  induction j with
  | zero => rfl
  | succ _ ih => rw [hold,Term.discard,ren,shiftRen,ih]; rfl

theorem retainRen (rs) (u : Term) (ρ) :
    (retain rs u).ren ρ = retain (rs.map (fun t => t.ren ρ)) (u.ren ρ) := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => rw [retain,ren,Term.discard,ren,shiftRen,ih]; rfl

theorem Uses.renamed (w : Uses j i t u) (h : Inj ρ) :
    Uses j (ρ i) (t.ren ρ) (u.ren ρ) := by
  induction w generalizing ρ with
  | var q => exact .var (fun e => q (h e))
  | lam _ ih => exact .lam (ih h.lift)
  | app _ _ l r => exact .app (l h) (r h)
  | call _ ih => rw [ren,ren,holdRen]; exact .call (ih h)

theorem Step.inside (h : Step n a b) (c : Context) : Step n (c.fill a) (c.fill b) := by
  cases h with
  | under f p l =>
    rw [← extendFill,← extendFill]
    exact .under (Only.extend f c) p l

theorem Step.renamed (w : Step n a b) (h : Inj ρ) :
    Step n (a.ren ρ) (b.ren ρ) := by
  cases w with
  | @under t u rs c y l =>
    induction c generalizing ρ with
    | hole =>
      have v := y.renamed h.lift
      rw [shiftRen] at v
      rw [Context.fill,Context.fill,ren,ren,supplyRen,retainRen]
      apply Step.under .hole
      · rw [List.length_map]
        exact v
      · rwa [List.length_map]
    | lam _ ih => exact (ih h.lift).inside (.lam .hole)
    | fn _ v ih => exact (ih h).inside (.fn .hole (v.ren ρ))
    | arg v _ ih => exact (ih h).inside (.arg (v.ren ρ) .hole)

theorem Steps.shifted (s : Steps n t u) : Steps n t.shift u.shift := by
  induction s with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.renamed (ρ := Nat.succ) (fun _ _ => Nat.succ.inj)) ih

inductive Entries (n : Nat) : List Term → List Term → Prop where
  | nil : Entries n [] []
  | cons : Steps n t u → Entries n ts us → Entries n (t::ts) (u::us)

theorem collected (s : Entries n ts us) :
    SameAt n (ts.foldr (fun t f => .app f t.shift) (.var 0))
      (us.foldr (fun t f => .app f t.shift) (.var 0)) := by
  induction s with
  | nil => exact .refl _
  | cons h _ ih => exact ih.app h.shifted.same

theorem listAgreement {r : Nat → Nat} (s : Entries n ts us)
    (h : Compiled (n-2) m us es) (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Contact.Local.decideTerm n (original m r ts) = true ↔ test n r es := by
  rw [Contact.Local.exactDecision (by omega),← direct h pos l]
  exact giveSame (wrapSame (collected s).lam m) m (fun i => first (r i)) .hole

end FrontierResearch.JointSupply.Short

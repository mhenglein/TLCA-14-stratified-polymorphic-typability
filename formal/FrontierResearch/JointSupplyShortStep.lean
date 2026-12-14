import FrontierResearch.JointSupplyShortExact

namespace FrontierResearch.JointSupply.Short
open Term Ty Only Relay Shell

/-- Replace one qualifying binding at any source position. -/
inductive Step (n : Nat) : Term → Term → Prop where
  | under {rs : List Term} (c : Context) : Uses rs.length 0 t u.shift → rs.length+2 ≤ n →
      Step n (c.fill (.app (.lam t) (supply rs))) (c.fill (retain rs u))

inductive Steps (n : Nat) : Term → Term → Prop where
  | nil : Steps n t t
  | cons : Step n t u → Steps n u v → Steps n t v

theorem Steps.same (s : Steps n t u) : SameAt n t u := by
  induction s with
  | nil => exact .refl _
  | cons h _ ih =>
    cases h with
    | under c p l => exact ((contextual p l).inside c).trans ih

theorem wrapSame (h : SameAt n t u) (m : Nat) : SameAt n (wrap m t) (wrap m u) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ih.lam

theorem giveSame (h : SameAt n t u) (m : Nat) (r) :
    SameAt n (Word.give m t r) (Word.give m u r) := by
  induction m generalizing t u with
  | zero => exact h
  | succ m ih => exact ih (h.app (.refl _))

theorem entry {r : Nat → Nat} (s : Steps n t u) (h : Compile (n-2) (plain m) u e)
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Contact.Local.decideTerm n (Overlap.block m (fun i => first (r i)) t) = true ↔
      test n r [e] := by
  rw [Contact.Local.exactDecision (by omega),← JointSupply.entry h pos l]
  exact giveSame (wrapSame s.same m) m (fun i => first (r i)) .hole

theorem agreement {r : Nat → Nat} (s : Steps n t (original m r ts))
    (h : Compiled (n-2) m ts es) (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Contact.Local.decideTerm n t = true ↔ test n r es :=
  (Contact.Local.exactDecision (by omega) _).trans ((s.same .hole).trans (direct h pos l))

/-- A deleted head occurrence pays for all new unused binders. -/
def weight (n : Nat) : Term → Nat
  | .var _ => n+1
  | .lam t => weight n t + 1
  | .app f t => weight n f + weight n t + 1

theorem weightRen (n) (t : Term) (ρ) : weight n (t.ren ρ) = weight n t := by
  induction t generalizing ρ <;> simp_all [ren,weight]

theorem weightHold (n j t) : weight n (hold j t) = weight n t + j := by
  induction j <;> simp_all [hold,Term.discard,weight,shift,weightRen,Nat.add_assoc]

theorem Uses.le (h : Uses j i t u) (n) : weight n u ≤ weight n t := by
  induction h <;> simp only [weight,weightHold] <;> omega

theorem weightSide (n) (rs : List Term) (f u) :
    weight n (retain rs u) + weight n f =
      weight n (run f (rs.map Term.shift)) + rs.length + weight n u := by
  induction rs generalizing f with
  | nil => simp [retain,run,Nat.add_comm]
  | cons r rs ih =>
    have e := ih (.app f r.shift)
    simp only [weight,shift,weightRen] at e
    simp only [retain,Term.discard,weight,List.map_cons,List.length_cons,run,shift,weightRen]
    omega

theorem weightContext (c : Context) (l : weight n u < weight n t) :
    weight n (c.fill u) < weight n (c.fill t) := by
  induction c <;> simp_all [Context.fill,weight]

theorem Step.decreases (h : Step n t u) : weight n u < weight n t := by
  cases h with
  | @under t u rs c p l =>
    apply weightContext
    have z := p.le n
    rw [shift,weightRen] at z
    have w := weightSide n rs (.var 0) u
    simp only [weight] at w
    simp only [supply,weight]
    omega

end FrontierResearch.JointSupply.Short

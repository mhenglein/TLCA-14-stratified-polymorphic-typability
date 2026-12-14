import FrontierResearch.TailCloseRange

namespace FrontierResearch.TailClose
open Span TailDemand

abbrev Assignment := Nat → Series

def Rule.agree (r : Rule) (n : Nat) (a : Assignment) :=
  (r.kind = .input → (a r.high).hit 0) →
  if r.kind = .result then Link n ((a r.high).drop r.gap) (a r.low)
  else Link n (a r.low) ((a r.high).drop r.gap)

def Fits (n : Nat) (a : Assignment) (rs : List Rule) := ∀ r ∈ rs, r.agree n a

def Match (n m k : Nat) (rs : List Rule) :=
  ∃ a : Assignment, (∀ i, (a i).Long k) ∧ (∀ i, i < m → (a i).hit 0) ∧ Fits n a rs

def slots (m : Nat) (a : Assignment) (i : Fin m) := a i.val

theorem Fits.cons : Fits n a (r::rs) ↔ r.agree n a ∧ Fits n a rs :=
  List.forall_mem_cons

theorem Fits.append : Fits n a (rs++ss) ↔ Fits n a rs ∧ Fits n a ss := by
  simp [Fits,or_imp,forall_and]

theorem Fits.keep (q : Fits n a rs) (u : Inside k b rs)
    (e : ∀ i, i < b → c i = a i) : Fits n c rs := by
  intro r h
  obtain ⟨l,m,_⟩ := u r h
  unfold Rule.agree
  rw [e _ l,e _ m]
  exact q _ h

theorem fitsSlot (i : Fin m) : Fits n a (rules k b (.slot i)) ↔ Link n (a i.val) (a b) := by
  have h : (a b).drop 0 = a b := Series.eqOf rfl (by simp [Series.drop])
  simp [rules,Fits,Rule.agree,h]

theorem fitsLater (t : Tree m) : Fits n a (rules k b (.later t)) ↔
    Link n (a (b+1)) ((a b).drop 1) ∧ Fits n a (rules k (b+1) t) := by
  simp only [rules,Fits.cons,Rule.agree]
  simp

theorem fitsJoin (f t : Tree m) : Fits n a (rules k b (.join f t)) ↔
    Link n ((a (b+1)).drop 1) (a b) ∧
    ((a (b+1)).hit 0 → Link n (a (b+1+size f)) ((a (b+1)).drop (k+1))) ∧
    Fits n a (rules k (b+1) f) ∧ Fits n a (rules k (b+1+size f) t) := by
  simp only [rules,Fits.cons,Fits.append,Rule.agree]
  simp

end FrontierResearch.TailClose

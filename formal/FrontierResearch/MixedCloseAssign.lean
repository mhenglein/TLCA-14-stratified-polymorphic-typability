import FrontierResearch.MixedBuildExact

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

abbrev Table := Nat → Series

def Good (n : Nat) (a : Series) := Valid n a ∧ 0 < a.height

def Agree (r : Rule) (n : Nat) (a : Table) : Prop :=
  match r.kind with
  | .input => Call n (a r.high) (a r.low)
  | .result => Link n ((a r.high).drop r.gap) (a r.low)
  | .plain => Link n (a r.low) ((a r.high).drop r.gap)

def Fits (n : Nat) (a : Table) (rs : List Rule) := ∀ r ∈ rs, Agree r n a

def Match (n m : Nat) (s : Nat → Nat) (rs : List Rule) :=
  ∃ a : Table, (∀ i, Good n (a i)) ∧ (∀ i, i < m → (a i).hit 0 (s i)) ∧ Fits n a rs

def slots (m : Nat) (a : Table) (i : Fin m) := a i.val

theorem Fits.cons : Fits n a (r::rs) ↔ Agree r n a ∧ Fits n a rs :=
  List.forall_mem_cons

theorem Fits.append : Fits n a (rs++ss) ↔ Fits n a rs ∧ Fits n a ss := by
  simp [Fits,or_imp,forall_and]

theorem Fits.keep (q : Fits n a rs) (u : TailClose.Inside 0 b rs)
    (e : ∀ i, i < b → c i = a i) : Fits n c rs := by
  intro r h
  obtain ⟨l,m,_⟩ := u r h
  unfold Agree
  rw [e _ l,e _ m]
  exact q _ h

theorem fitsSlot (i : Fin m) : Fits n a (rules 0 b (.slot i)) ↔ Link n (a i.val) (a b) := by
  simp [rules,Fits,Agree,Series.zero]

theorem fitsLater (t : Tree m) : Fits n a (rules 0 b (.later t)) ↔
    Link n (a (b+1)) ((a b).drop 1) ∧ Fits n a (rules 0 (b+1) t) := by
  simp [rules,Fits.cons,Agree]

theorem fitsJoin (f t : Tree m) : Fits n a (rules 0 b (.join f t)) ↔
    Link n ((a (b+1)).drop 1) (a b) ∧
    Call n (a (b+1)) (a (b+1+size f)) ∧
    Fits n a (rules 0 (b+1) f) ∧ Fits n a (rules 0 (b+1+size f) t) := by
  simp [rules,Fits.cons,Fits.append,Agree]

end FrontierResearch.MixedClose

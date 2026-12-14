import FrontierResearch.ManyCallsFactor

namespace FrontierResearch.ManyCalls
open Term Ty Word Difference Switch Hide

/-- In the observer's body, slot one is p and slot zero is z.
The inputs on the passive calls and the active empty entry are closed. -/
def passives (m : Nat) : Graph → Term
  | [] => .var 0
  | e :: g => .app (passives m g) (.app (.var 1) (entry m e))

def active (m k : Nat) (p : Term) :=
  give m (trail k (.app p (table m []))) (fun _ => first k)

def body (m k : Nat) (g : Graph) :=
  Term.lam (.app (passives m g) (active m k (.var 1)))

def test (m k : Nat) (g : Graph) :=
  Term.app (.lam (body m k g)) (first k)

theorem emitForm (p : Fits m g) :
    Scoped (m+1) (emit g) ∧ Final (emit g) ∧ arity (emit g) = 0 := by
  induction g with
  | nil => exact ⟨Nat.zero_lt_succ _,.var,rfl⟩
  | cons e g ih =>
    obtain ⟨a,b,z⟩ := ih (fun f h => p f (List.mem_cons_of_mem _ h))
    obtain ⟨u,v⟩ := p e List.mem_cons_self
    rcases e with ⟨_,_⟩
    exact ⟨⟨a,Nat.succ_lt_succ u,Nat.succ_lt_succ v⟩,b.app (.app .var .var rfl) z,rfl⟩

theorem tableForm (p : Fits m g) : Scoped 0 (table m g) ∧ Final (table m g) := by
  obtain ⟨a,b,_⟩ := emitForm p
  exact ⟨Word.wrapped (by rw [Nat.zero_add]; exact a),wrapFinal b.lam _⟩

theorem tableScoped (p : Fits m g) (i : Nat) : Scoped i (table m g) :=
  (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp (tableForm p).1) (Nat.zero_le _))

theorem empty (m : Nat) : Fits m [] := by intro e h; cases h

theorem passivesForm (p : Fits m g) :
    Scoped 2 (passives m g) ∧ Final (passives m g) ∧ arity (passives m g) = 0 := by
  induction g with
  | nil => exact ⟨Nat.zero_lt_succ _,.var,rfl⟩
  | cons e g ih =>
    obtain ⟨a,b,z⟩ := ih (fun f h => p f (List.mem_cons_of_mem _ h))
    have s := atEdge p List.mem_cons_self
    exact ⟨⟨a,Nat.lt_succ_self 1,tableScoped s 2⟩,b.app (.app .var (tableForm s).2 rfl) z,rfl⟩

theorem projectionsForm (m k : Nat) (c : Scoped i f) (h : Final f) (z : arity f = 0) :
    Scoped i (give m f (fun _ => first k)) ∧ Final (give m f (fun _ => first k)) := by
  have t : Scoped i (first k) :=
    (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp (Silent.firstScoped k)) (Nat.zero_le _))
  induction m generalizing f with
  | zero => exact ⟨c,h⟩
  | succ m ih => exact ih ⟨c,t⟩ (h.app (Silent.firstFinal k) z) rfl

theorem receiver (m k : Nat) : Scoped 0 (probe m k) ∧ Final (probe m k) := by
  obtain ⟨a,b⟩ := projectionsForm m k (i := 1) (f := .var 0) Nat.zero_lt_one .var rfl
  exact ⟨a,b.lam⟩

theorem singleRedex (k : Nat) (p : Fits m g) :
    Scoped 0 (test m k g) ∧ OnlyRoot (test m k g) ((body m k g).subst (single (first k))) := by
  obtain ⟨a,b,z⟩ := passivesForm p
  have e := empty m
  obtain ⟨u,v⟩ := projectionsForm m k (i := 2)
    (closedTrail k (u := .app (.var 1) (table m [])) ⟨Nat.lt_succ_self 1,tableScoped e _⟩)
    (normalTrail k (.app .var (tableForm e).2 rfl) rfl) (flatTrail k rfl)
  exact ⟨⟨⟨a,u⟩,Silent.firstScoped k⟩,onlyBeta (b.app v z).lam (Silent.firstFinal k)⟩

end FrontierResearch.ManyCalls

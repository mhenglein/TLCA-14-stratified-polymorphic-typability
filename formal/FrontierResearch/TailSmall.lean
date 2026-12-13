import FrontierResearch.TailGap

namespace FrontierResearch.Tail
open Term Ty Uniform Relay

/-- A type of I shared with a constant returning a projection already
rules out self-application at two, even for the shortest projection. -/
theorem atTwo (i : Reduced 2 Γ ident t q) (v : Reduced 2 Γ (constant m) t p)
    (c : Clean (.scope 0) Γ) : Frame 1 t := by
  generalize e : ident = u at i
  induction i generalizing p with
  | var | app => cases e
  | @lam a _ _ b _ ca _ d =>
    cases e
    obtain ⟨_,proj⟩ := bodyAt v
    have h := gap proj
    obtain ⟨l,f⟩ := Feed.bound (Feed.start (i := 0)) d.forget (a := a) rfl
    refine ⟨?_,by omega⟩
    rcases terminal ca with z | ⟨x,z⟩
    · exact .inr z
    · have y := (f x z).2
      exact .inl (by omega)
  | gen _ cost d ih =>
    obtain ⟨_,v'⟩ := reopen v c (d.forget.closed c) (of_decide_eq_true cost).2
    exact (Frame.close (ih v' c e)).1
  | inst h =>
    cases e
    exact (noOpenLambda h).elim

theorem small (d : Joint n dup ident (constant m)) : 3 ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  have le : n ≤ 2 := by omega
  obtain ⟨Γ,a,_,c,f,i,v⟩ := d
  obtain ⟨_,g⟩ := normalize (f.mono le) c
  obtain ⟨_,l⟩ := normalize (i.mono le) c
  obtain ⟨_,r⟩ := normalize (v.mono le) c
  obtain ⟨_,body⟩ := bodyAt g
  exact (atTwo l r (pruneClean c)).noSelf rfl body.forget

def endo (a : Ty) := Ty.arr a a
def code := Ty.all (endo (endo (.ref 0)))

theorem codeClosed : Closed code :=
  ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one⟩,⟨Nat.zero_lt_one,Nat.zero_lt_one⟩⟩

theorem both (n : Nat) :
    Deriv n [] ident code ∧ Deriv n [] (constant 0) code := by
  have g : Clean (.fresh 0) [] := by simp [Clean]
  have c : Closed (endo (.atom 0)) := ⟨True.intro,True.intro⟩
  have i : Deriv n [] ident (endo (endo (.atom 0))) := .lam c (.var rfl)
  have v : Deriv n [] (constant 0) (endo (endo (.atom 0))) :=
    .lam c (.lam (a := .atom 0) True.intro (.var rfl))
  exact ⟨.gen g i,.gen g v⟩

theorem useCode (pos : 3 ≤ n) (h : Deriv n Γ t code) (a : Ty) (c : Closed a) :
    Deriv n Γ t (endo (endo a)) :=
  .inst h (by exact pos) c

theorem permitted (pos : 3 ≤ n) : Joint n dup ident (constant 0) := by
  have x : Deriv n [code] (.var 0) code := .var rfl
  have c : Closed (.atom 0) := True.intro
  have g := useCode pos x (.atom 0) c
  have f := useCode pos x (endo (.atom 0)) ⟨c,c⟩
  exact ⟨[],code,_,by simp [Clean],.lam codeClosed (.app f g),both _⟩

theorem criterion (n m : Nat) :
    Joint n dup ident (constant m) ↔ m = 0 ∧ 3 ≤ n := by
  constructor
  · intro d
    exact ⟨Nat.eq_zero_of_not_pos (fun h => Tail.impossible h d),small d⟩
  · rintro ⟨rfl,pos⟩
    exact permitted pos

end FrontierResearch.Tail

import FrontierResearch.HiddenSplit

namespace FrontierResearch.Hide
open Term Ty Relay Switch

/-- The left call selects v, receives k further arguments and then I.
The right call supplies only u. -/
def body (k : Nat) (u v : Term) : Term :=
  .app (.app (trail k (.app (.var 0) v)) ident) (.app (.var 0) u)

def box (k : Nat) (u v : Term) := Term.app (.lam (body k u v)) (first k)

def hide (k : Nat) (t : Term) := box k (payload t) dummy

theorem switchBox (le : n ≤ k+1) :
    SwapStep n (box k u v) (box k v u) :=
  .root le (.both (.left (trailRoute k .atCall)) .atCall)

theorem recover (pos : 1 ≤ n) (le : n ≤ k+1) (ok : Typable n (hide k t)) :
    Typable n t := by
  have swapped : Typable n (box k dummy (payload t)) := ok.swap (switchBox le)
  have f := (swapped.step .root).function
  rw [subst,trailSub,subst,subst,(payloadForm t).1.keepSub (by simp)] at f
  obtain ⟨_,run⟩ := (deliver k (payload t)).fn (v := ident)
  exact unpack pos (f.steps run)

theorem weakenClosed (h : Deriv n [] t a) : Deriv n Γ t a := by
  have z := h.move (Δ := Γ) (ρ := id) (by simp [Clean]) (by simp)
  rwa [renId] at z

theorem identityType (n : Nat) : Deriv n [] ident polyId :=
  .gen (Γ := []) (x := 0) (a := .arr (.atom 0) (.atom 0)) (by simp [Clean])
    (.lam True.intro (.var rfl))

theorem dummyType (n : Nat) : Deriv n [] dummy port := by
  have f : Clean (.fresh 0) [polyId] := by simp [Clean,polyId,Ty.ok,Guard.down,Guard.refOK]
  have q : Deriv n [Ty.atom 0,polyId] ident answer := .lam Nat.zero_lt_one (.var rfl)
  exact .lam (a := polyId) ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
    (.gen f (.lam (a := .atom 0) True.intro q))

theorem buildBox (pos : 2 ≤ n) (u : Deriv n [] t a)
    (p : Deriv n [] (first k) s)
    (l : Deriv n [s] (.var 0) (.arr port (waitFor k port)))
    (r : Deriv n [s] (.var 0) (.arr a (waitFor k a))) :
    Typable n (box k t dummy) := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  have v := dummyType n
  have left := trailType pos k (v.closed c) (.app l (weakenClosed v))
  have x := Deriv.app left (weakenClosed (identityType n))
  have right := Deriv.app r (weakenClosed u)
  have a' := waitClosed k (u.closed c)
  have b : Closed answer := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
  have g := skipCall (r := 0) x pos b a'
  exact ⟨[],_,c,.app (.lam (p.closed c) (.app g right)) p⟩

theorem shareBox (pos : 2 ≤ n) (k : Nat) (h : Typable n t) : Typable n (hide k t) := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  have u := payloadType pos h
  exact buildBox pos u (monoFirst k c (u.closed c)) (.var rfl) (.var rfl)

theorem separateBox (le : k+2 ≤ n) (t : Term) : Typable n (hide k t) := by
  have c : Clean (.scope 0) [] := by simp [Clean]
  obtain ⟨Γ,a,_,d⟩ := monotone (n := 1) (m := n) (by omega) (payloadForm t).2.2
  have u : Deriv n [] (payload t) a := by
    simpa using cutEnv d (k := 0) ((scopedIff _).mp (payloadForm t).1)
  have p : Deriv n [selector k] (.var 0) (selector k) := .var rfl
  exact buildBox (by omega) u (projectionType k n)
    (startCall p le ((dummyType n).closed c)) (startCall p le (u.closed c))

/-- For any fixed order in the question, take k = n−1.
The uncalled input then carries the entire membership problem. -/
theorem exactBox (pos : 2 ≤ n) (k : Nat) (t : Term) :
    Typable n (hide k t) ↔ Typable n t ∨ k+2 ≤ n := by
  constructor
  · intro d
    by_cases high : k+2 ≤ n
    · exact .inr high
    exact .inl (recover (by omega) (by omega) d)
  · exact fun h => h.elim (shareBox pos k) (fun le => separateBox le t)

end FrontierResearch.Hide

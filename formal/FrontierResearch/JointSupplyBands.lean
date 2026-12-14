import FrontierResearch.JointSupplyBalance

namespace FrontierResearch.JointSupply.Balance
open MixedLower

/-- Place d unused domains in front of a row. -/
def delayRow : Nat → Series → Series
  | 0, b => b
  | d+1, b =>
    let c := delayRow d b
    ⟨c.height+1,fun i k => 0 < i ∧ c.hit (i-1) k,fun i => c.long (i-1)⟩

theorem advance (d) (b : Series) : (delayRow (d+1) b).drop 1 = delayRow d b := by
  simp [Series.drop,delayRow,Nat.add_comm 1]

theorem allowed (v : Valid n b) (d) : Valid n (delayRow d b) := by
  induction d with
  | zero => exact v
  | succ d ih =>
    rw [delayRow]
    constructor
    · rintro i k ⟨p,h⟩
      have e := ih.room _ _ h
      exact ⟨e.1,by dsimp; omega⟩
    · exact fun _ _ _ h k => ih.same _ _ _ h.2 k.2

theorem held {s : Fin m → Series} {i : Fin m}
    (u : Link n (s i) b) (v : Valid n b) (d) :
    Read n s (waitAt i d) (delayRow d b) := by
  induction d with
  | zero => exact .slot v u
  | succ d ih => exact .later (allowed v _) ih (by rw [advance]; exact Link.refl ..)

theorem consumed {s : Fin 4 → Series} (v : Valid n b) (y : Valid n (s 3)) (d)
    (w : s 0 = delayRow d b) : Read n s (repeatY d) b := by
  induction d generalizing b with
  | zero => exact .slot v (by rw [w,delayRow]; exact Link.refl ..)
  | succ d ih =>
    have op : Read n s (repeatY d) (delayRow 1 b) := by
      apply ih (allowed v _)
      rw [w]
      have eq (j : Nat) : delayRow (j+1) b = delayRow j (delayRow 1 b) := by
        induction j with
        | zero => rfl
        | succ j e => rw [delayRow,e]; rfl
      exact eq d
    have r : (delayRow 1 b).drop 1 = b := advance 0 _
    exact .join v op (.slot y (Link.refl ..)) (by rw [r]; exact Link.refl ..)
      (fun _ h => False.elim (Nat.lt_irrefl _ h.1))

theorem marked (p : Present b) (j) : Present (delayRow j b) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    obtain ⟨i,k,z⟩ := ih
    exact ⟨i+1,k,by omega,z⟩

theorem trialRead {s : Fin 3 → Series} (v : Valid n b) (y : Valid n (s 2))
    (u : Link n (s 0) b) (t : Link n (s 1) b) (p : Present b) (j) :
    Read n s (trialGraph j j j) b := by
  let h := delayRow j b
  have g : Valid n h := allowed v _
  have a : Read n (push h s) (repeatY j) b := consumed v y j rfl
  have c : Present h := marked p j
  apply Read.bind v (.blank g c) _ (Link.refl ..)
  apply Read.bind v a _ (Link.refl ..)
  apply Read.bind v (u := b) _ _ (Link.refl ..)
  · exact .check v (held (s := push b (push h s)) (i := 2) u v j)
      (Link.refl ..) (Link.refl ..)
  · exact .check v (held (s := push b (push b (push h s))) (i := 4) t v j)
      (Link.refl ..) (Link.refl ..)

end FrontierResearch.JointSupply.Balance

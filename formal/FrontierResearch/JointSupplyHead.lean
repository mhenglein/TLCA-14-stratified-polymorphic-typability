import FrontierResearch.JointSupplyNarrow

namespace FrontierResearch.JointSupply
open MixedLower

/-- A compulsory input comparison or a value reference mentions its
source. The auxiliary result position of a check is never a source. -/
def Absent : Expr m → Fin m → Prop
  | .blank, _ => True
  | .slot i, j => j ≠ i
  | .later t, i => Absent t i
  | .join f t, i => Absent f i ∧ Absent t i
  | .bind a t, i => Absent a i ∧ Absent t i.succ
  | .check j _ t, i => i ≠ j ∧ Absent t i

/-- Forget the argument subtrees of a common head, keeping exactly the
number of applications and the possibility of each argument. -/
def spur (i : Fin m) : Nat → Expr m
  | 0 => .slot i
  | d+1 => .join (spur i d) .blank

theorem spurAbsent {i j : Fin m} (h : i ≠ j) (d) : Absent (spur j d) i := by
  induction d with
  | zero => exact h
  | succ _ ih => exact ⟨ih,True.intro⟩

theorem spurOrigin (i : Fin m) (d) : Origin (spur i d) i d := by
  induction d with
  | zero => exact .slot
  | succ _ ih => exact .join ih

def Feeds (n : Nat) (a : Series) (d : Nat) :=
  ∀ j, j < d → ∃ v, Valid n v ∧ Present v ∧ Call n (a.drop j) v

theorem Origin.feeds {s : Fin m → Series} {t : Expr m}
    (o : Origin t i d) (v : Read n s t r) (g : ∀ i, Valid n (s i))
    (pr : ∀ i, Present (s i)) : Feeds n (s i) d := by
  induction o generalizing r with
  | slot => exact fun _ h => by omega
  | @join _ f i d t o ih =>
    cases v with
    | join _ h p _ q =>
      intro j l
      by_cases lt : j < d
      · exact ih h g pr _ lt
      · have eq : j = d := by omega
        subst j
        obtain ⟨a,u⟩ := o.principal h g
        exact ⟨_,p.valid,p.present pr,backCall a.valid u q⟩
  | outer _ ih =>
    cases v with
    | bind _ h p _ =>
      simpa only [pushSucc] using ih p (pushAll h.valid g) (pushAll (h.present pr) pr)
  | @inner _ a i d t k o _ free x y =>
    cases v with
    | bind _ h p _ =>
      intro j l
      by_cases lt : j < d
      · exact x h g pr _ lt
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
        obtain ⟨u,e⟩ := o.principal h g
        have f := y (pullInput e free p) (pushAll u.valid g) (pushAll (u.present pr) pr)
        rw [← Series.twice]
        exact f w (by omega)

theorem readSpur {s : Fin m → Series} (v : Valid n (s i)) (h : Feeds n (s i) d) :
    Read n s (spur i d) ((s i).drop d) := by
  induction d with
  | zero =>
    rw [Series.zero]
    exact .slot v (Link.refl ..)
  | succ d ih =>
    obtain ⟨_,g,pr,q⟩ := h d (by omega)
    have f := ih (fun j l => h j (by omega))
    rw [← Series.twice]
    exact .join (MixedBuild.dropValid f.valid _) f (.blank g pr) (Link.refl ..) q

end FrontierResearch.JointSupply

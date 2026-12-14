import FrontierResearch.JointSupplyExact

namespace FrontierResearch.JointSupply
open MixedLower

/-- The named position is never the target of a mandatory input comparison. -/
def Loose : Expr m → Fin m → Prop
  | .slot _, _ | .blank, _ => True
  | .later t, i => Loose t i
  | .join f t, i => Loose f i ∧ Loose t i
  | .bind a t, i => Loose a i ∧ Loose t i.succ
  | .check j _ t, i => i ≠ j ∧ Loose t i

/-- Follow the head through applications and local bindings. Stop at
an unused lambda. The number counts applications on this path. -/
inductive Origin : {m : Nat} → Expr m → Fin m → Nat → Prop where
  | slot : Origin (.slot i) i 0
  | join : Origin f i d → Origin (.join f t) i (d+1)
  | outer : Origin t i.succ d → Origin (.bind a t) i d
  | inner : Origin a i d → Origin t 0 j → Loose t 0 → Origin (.bind a t) i (d+j)

theorem Read.pull {a b : Fin m → Series} (v : Read n b t r)
    (l : ∀ i, Link n (a i) (b i)) (z : ∀ i, a i ≠ b i → Loose t i) : Read n a t r := by
  induction v with
  | blank g pr => exact .blank g pr
  | slot g e => exact .slot g ((l _).trans e)
  | later g _ e ih => exact .later g (ih l z) e
  | join g _ _ e q x y => exact .join g (x l (fun i h => (z i h).1)) (y l (fun i h => (z i h).2)) e q
  | bind g _ _ e x y =>
    refine .bind g (x l (fun i h => (z i h).1)) (y ?_ ?_) e
    · intro i
      cases i using Fin.cases with
      | zero => exact Link.refl _ _
      | succ i => simpa using l i
    · intro i h
      cases i using Fin.cases with
      | zero => exact (h rfl).elim
      | succ i => exact (z i (by simpa using h)).2
  | @check _ _ _ _ i j s g _ e f ih =>
    have eq : a i = s i := Classical.byContradiction fun h => (z i h).1 rfl
    rw [← eq] at e
    exact .check g (ih l (fun i h => (z i h).2)) e ((l j).trans f)

theorem pullInput {s : Fin m → Series} (h : Link n x y) (z : Loose t 0)
    (v : Read n (push y s) t r) : Read n (push x s) t r := by
  apply v.pull
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => simp only [pushSucc]; exact Link.refl _ _
  · intro i e
    cases i using Fin.cases with
    | zero => exact z
    | succ i => simp only [pushSucc,ne_eq,not_true_eq_false] at e

theorem backLate (e : Link n a b) (l : n ≤ j+1) :
    Link n (b.drop j) (a.drop j) := by
  have u := e.drop j
  refine ⟨u.eq.symm,fun d k => e.back (j+d) k (by omega),fun d k _ => u.send d k,?_⟩
  intro d k w
  exact (e.keep _ _ (e.back (j+d) k (by omega) w)).symm

/-- A comparison activated at a more general head must already be
satisfied at the use. Its return occurs beyond the backward threshold. -/
theorem backCall (g : Valid n a) (e : Link n a b) (w : Call n b t) : Call n a t := by
  intro k h
  obtain ⟨z,r⟩ := w k (e.send _ _ h)
  have l := (g.room _ _ h).1
  exact ⟨(e.keep _ _ h).mpr z,r.trans (backLate e (by omega))⟩

/-- Whenever a reading exists, the expression can also be read at
the indicated suffix, which compares into every result. -/
theorem Origin.principal {s : Fin m → Series} {t : Expr m}
    (o : Origin t i d) (v : Read n s t r) (g : ∀ j, Valid n (s j)) :
    Read n s t ((s i).drop d) ∧ Link n ((s i).drop d) r := by
  induction o generalizing r with
  | slot =>
    cases v with
    | slot _ l =>
      rw [Series.zero]
      exact ⟨.slot (g _) (Link.refl _ _),l⟩
  | @join _ f i d t _ ih =>
    cases v with
    | join _ h p l q =>
      obtain ⟨u,e⟩ := ih h g
      rw [← Series.twice]
      exact ⟨.join (MixedBuild.dropValid u.valid _) u p (Link.refl _ _)
        (backCall u.valid e q),(e.drop 1).trans l⟩
  | outer _ ih =>
    cases v with
    | bind _ h p l =>
      obtain ⟨u,e⟩ := ih p (pushAll h.valid g)
      simp only [pushSucc] at u e
      exact ⟨.bind u.valid h u (Link.refl _ _),e.trans l⟩
  | inner _ _ free x y =>
    cases v with
    | bind _ h p l =>
      obtain ⟨u,e⟩ := x h g
      have b := pullInput e free p
      obtain ⟨w,z⟩ := y b (pushAll u.valid g)
      rw [← Series.twice]
      exact ⟨.bind w.valid u w (Link.refl _ _),z.trans l⟩

end FrontierResearch.JointSupply

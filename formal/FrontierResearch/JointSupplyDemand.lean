import FrontierResearch.JointSupplyOrigin

namespace FrontierResearch.JointSupply
open MixedLower

/-- A path from i absorbs at least j arguments, possibly across local
bindings. Observe the path anywhere in the compiled body. -/
inductive Acts : {m : Nat} → Fin m → Nat → Expr m → Prop where
  | here : Origin t i k → j ≤ k → Acts i j t
  | later : Acts i j t → Acts i j (.later t)
  | left : Acts i j f → Acts i j (.join f a)
  | right : Acts i j a → Acts i j (.join f a)
  | arg : Acts i j a → Acts i j (.bind a b)
  | body : Acts i.succ j b → Acts i j (.bind a b)
  | check : Acts i j a → Acts i j (.check u v a)

/-- Each consumed mark is required and the final result is tall. -/
def Demand (n j : Nat) (b : Series) :=
  n+j ≤ b.height ∧ ∀ d k, d < j → b.hit d k → b.long d

theorem Origin.demand {s : Fin m → Series} {t : Expr m}
    (o : Origin t i j) (v : Read n s t b) (g : ∀ i, Valid n (s i))
    (r : ∀ i, Present (s i)) (pos : 1 ≤ n) : Demand n j (s i) := by
  have len : n+j ≤ (s i).height := by
    have h := v.tall r
    have e := ((o.principal v g).2).eq
    simp only [Series.drop] at e
    omega
  refine ⟨len,?_⟩
  clear len
  induction o generalizing b with
  | slot => exact fun _ _ h => by omega
  | @join _ f i j t o ih =>
    cases v with
    | join _ a _ _ q =>
      intro d k l z
      by_cases lt : d < j
      · exact ih a g r d k lt z
      · obtain rfl : d = j := by omega
        have e := (o.principal a g).2
        exact (backCall (MixedBuild.dropValid (g i) d) e q k z).1
  | outer _ ih =>
    cases v with
    | bind _ h p _ =>
      simpa only [pushSucc] using ih p (pushAll h.valid g) (pushAll (h.present r) r)
  | @inner _ a i j t l o _ _ x y =>
    cases v with
    | bind _ h p _ =>
      intro d k u z
      by_cases lt : d < j
      · exact x h g r d k lt z
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
        have cmp := (o.principal h g).2
        apply (cmp.keep w k z).mpr
        exact y p (pushAll h.valid g) (pushAll (h.present r) r)
          w k (show w < l by omega) (cmp.send _ _ z)

theorem Acts.demand {s : Fin m → Series} {t : Expr m}
    (o : Acts i j t) (v : Read n s t b) (g : ∀ i, Valid n (s i))
    (r : ∀ i, Present (s i)) (pos : 1 ≤ n) : Demand n j (s i) := by
  induction o generalizing b with
  | here f l =>
    obtain ⟨h,q⟩ := f.demand v g r pos
    exact ⟨by omega,fun d k u => q d k (by omega)⟩
  | later _ ih => cases v with | later _ h _ => exact ih h g r
  | left _ ih => cases v with | join _ h _ _ _ => exact ih h g r
  | right _ ih => cases v with | join _ _ h _ _ => exact ih h g r
  | arg _ ih => cases v with | bind _ h _ _ => exact ih h g r
  | body _ ih =>
    cases v with
    | bind _ h p _ =>
      simpa only [pushSucc] using ih p (pushAll h.valid g) (pushAll (h.present r) r)
  | check _ ih => cases v with | check _ h _ _ => exact ih h g r

end FrontierResearch.JointSupply

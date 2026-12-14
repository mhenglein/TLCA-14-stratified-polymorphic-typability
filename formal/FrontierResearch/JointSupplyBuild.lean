import FrontierResearch.JointSupplyRead

namespace FrontierResearch.JointSupply
open Term Ty MixedLower MixedBuild

noncomputable def model (p : Nat) (b : Series) := form p (row p b)

theorem closedModel (p : Nat) (b : Series) : Closed (model p b) := MixedBuild.valid ..

def Gives (p : Nat) (Γ : List Ty) (s : Fin m → Term) (a : Fin m → Series) :=
  ∀ i, Deriv (p+2) Γ (s i) (model p (a i))

theorem Gives.extend (v : Gives p Γ s a) (c : Clean (.scope 0) Γ) (b : Series) :
    Gives p (model p b :: Γ) (under s) (push b a) := by
  intro i
  cases i using Fin.cases with
  | zero => exact .var rfl
  | succ i =>
    simp only [under,pushSucc]
    exact (v i).shift c

theorem realize {a : Fin m → Series} {s : Fin m → Term} (g : ∀ i, Valid (p+2) (a i))
    (w : ∀ i, Present (a i)) (r : Read (p+2) a t b)
    (c : Clean (.scope 0) Γ) (v : Gives p Γ s a) :
    Deriv (p+2) Γ (t.term s) (model p b) := by
  induction r generalizing Γ with
  | slot h e => exact useLink (g _) h e (v _)
  | @later _ b _ t u h r e ih =>
    have y := r.tall w
    have z := e.eq
    simp only [Series.drop] at z
    rw [Expr.term,Term.discard]
    apply introduce (by rw [height]; omega)
    intro x
    rw [MixedBuild.shift]
    apply useLink r.valid (dropValid h 1) e
    exact (ih g w c v).shift c
  | @join _ b _ f u t y h df dt e q ihf iht =>
    have z := df.tall w
    apply useLink (dropValid df.valid 1) h e
    rw [← MixedBuild.shift,Expr.term]
    apply eliminate (by rw [height]; omega) (closedModel p y) (ihf g w c v)
    by_cases hs : ∃ k, u.hit 0 k
    · obtain ⟨k,d⟩ := hs
      obtain ⟨m,l⟩ := q k d
      rw [copy p df.valid d m,Nat.zero_add]
      exact useLink dt.valid (dropValid df.valid _) l (iht g w c v)
    · rw [empty _ _ hs]
      exact iht g w c v
  | bind h arg body e iha ihb =>
    have d := iha g w c v
    have cl := d.closed c
    have z := ihb (pushAll arg.valid g) (pushAll (arg.present w) w)
      (List.forall_mem_cons.mpr ⟨cl,c⟩) (v.extend c _)
    exact useLink body.valid h e (.app (.lam cl z) d)

/-- A collector exposes every entry without changing its outer bindings. -/
theorem listed {t : Expr m} {ts : List (Expr m)} (h : t ∈ ts) (s : Fin m → Term) :
    Overlap.Find (t.term s) (.lam (collect s ts)) := by
  apply Overlap.Find.under
  induction ts with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .arg .here
    · exact .fn (ih h)

theorem observer {ts : List (Expr m)} {s : Fin m → Term}
    (pos : 1 ≤ n) (c : Clean (.scope 0) Γ)
    (h : ∀ t ∈ ts, ∃ x, Deriv n Γ (t.term s) x) :
    Deriv n Γ (.lam (collect s ts)) (.arr bottom bottom) := by
  have cl : Closed bottom := Nat.zero_lt_one
  apply Deriv.lam cl
  induction ts with
  | nil => exact .var rfl
  | cons t ts ih =>
    obtain ⟨_,d⟩ := h t List.mem_cons_self
    have f := ih fun u e => h u (List.mem_cons_of_mem _ e)
    exact .app (fromLeaf f pos ⟨d.closed c,cl⟩) (d.shift c)

end FrontierResearch.JointSupply

import FrontierResearch.SkipProbe

namespace FrontierResearch.Skip
open Span Span.Tree

/-- A common row for x delayed by e and for y. The extra slot z
has exactly the length that y must accept as a first input. -/
def row (k e : Nat) (i : Fin 5) : Nat :=
  if i = 0 then 3*(k+1) else if i = 1 then 2*(k+1) else
  if i = 2 then 2*(k+1)-e else if i = 3 then 3*(k+1)-e else k+1

theorem high (v : e ≤ k) (i) : k+1 ≤ row k e i := by
  unfold row
  repeat' first | split | omega

theorem fill (v : e ≤ k) (f : t.Enough k (row k e))
    (w : t.result k = ((2 : Fin 5), k+e)) (l : j ≤ k) :
    (trail j t).Enough k (row k e) := by
  induction j with
  | zero => exact f
  | succ j ih =>
    refine ⟨ih (by omega),True.intro,?_⟩
    rintro ⟨i,z⟩
    have p := pending (j := j) w (by omega)
    simp [lengthAt,p,row,result] at z ⊢
    repeat' first | split at z | omega

theorem skipped {u : Tree 5} (v : e ≤ k) (pos : 0 < e)
    (q : u.Enough k (row k e)) (r : u.result k = (2,e)) :
    Pass k (pair k u 1) ∧ Ready k (pair k u 4) := by
  have a : offer.Enough k (row k e) := by
    simp [offer,Enough,lengthAt,result,row]; omega
  let f := join (slot 0) u
  have w : f.result k = (2,k+e) := by simp [f,result,r]
  have b : f.Enough k (row k e) := by
    refine ⟨True.intro,q,?_⟩
    simp [lengthAt,result,r,row]; omega
  have c := fill v b w (Nat.le_refl k)
  have p : (trail k f).result k = (2,e) := by
    simpa using pending (j := k) w (by omega)
  have d : (ask k u 4).Enough k (row k e) := by
    refine ⟨c,True.intro,?_⟩
    change marked _ (lengthAt k _ (trail k f)) → lengthAt k _ (trail k f) = _
    simp [lengthAt,p,result,row]; omega
  have fit (t : Tree 5) (h : t.Enough k (row k e)) : t.Fits k (row k e) := by
    induction t with
    | slot => trivial
    | later _ ih => exact ih h
    | join t _ x y =>
      exact ⟨x h.1,y h.2.1,fun z => h.2.2 ⟨(t.result k).1,by simp [lengthAt,z]⟩⟩
  have b' : (ask k u 1).Fits k (row k e) := by
    refine ⟨fit _ c,True.intro,?_⟩
    change (result k (trail k f)).2 = 0 → _
    simp [p,Nat.ne_of_gt pos]
  exact ⟨⟨_,high v,by simpa [pair] using And.intro (fit _ a) b'⟩,
    ⟨_,high v,by simpa [pair] using And.intro a d⟩⟩

end FrontierResearch.Skip

import FrontierResearch.ColumnShare
import FrontierResearch.RelayProof

namespace FrontierResearch.Column
open Term Ty Uniform Relay

/-- Contract in the receiver, renormalizing all three proofs together.
No new choice of type for either input is made. -/
theorem reduceTogether (d : Joint n h x y) (s : Run h g) : Joint n g x y := by
  obtain ⟨_,z⟩ := s
  induction z with
  | nil => exact d
  | cons b _ ih =>
    obtain ⟨Γ,a,w,c,f,l,r⟩ := d
    obtain ⟨_,h⟩ := normalize f c
    obtain ⟨_,u⟩ := normalize l c
    obtain ⟨_,v⟩ := normalize r c
    exact ih ⟨_,_,_,pruneClean c,h.contract (pruneClean c) b,u.forget,v.forget⟩

/-- Keep both selected entries at one type while the two calls run.
Equality of just the independent outcomes would not imply this. -/
theorem joint (l w l' w' : List Bool) (el : l.length = l'.length)
    (ew : w.length = w'.length) (cost : n ≤ w.length+1)
    (d : Typable n (test m l.length w.length (l ++ i :: w) (l' ++ j :: w'))) :
    Joint n dup (item m i) (item m j) := by
  obtain ⟨Γ,_,c,z⟩ := d
  obtain ⟨_,q⟩ := normalize z c
  obtain ⟨_,_,_,_,core,_,_,_⟩ := q.decompose
  cases core with
  | app f s =>
    have g := pruneClean (n := n) c
    obtain ⟨a,ca,p,_⟩ := rigid s g cost
    obtain ⟨_,body⟩ := bodyAt f
    obtain ⟨_,_,u,v⟩ := appParts body.forget
    obtain ⟨x,t⟩ := restoreCall p ca g s.forget u
    rw [el,ew] at s
    rw [el] at p
    obtain ⟨y,r⟩ := restoreCall p ca g s.forget v
    have run := ((deliver m l w (.var 0) .var).fn.trans (deliver m l' w' (.var 0) .var).arg).lam
    exact reduceTogether ⟨_,_,_,g,.lam ca (.app t r),x,y⟩ run

theorem necessary (l w l' w' : List Bool) (el : l.length = l'.length)
    (ew : w.length = w'.length) (cost : n ≤ w.length+1) (tall : n ≤ m+1)
    (d : Typable n (test m l.length w.length (l ++ i :: w) (l' ++ j :: w'))) :
    i = j := by
  have h := joint l w l' w' el ew cost d
  cases i <;> cases j
  · rfl
  · exact (impossible tall h).elim
  · exact (impossible tall h.swap).elim
  · rfl

end FrontierResearch.Column

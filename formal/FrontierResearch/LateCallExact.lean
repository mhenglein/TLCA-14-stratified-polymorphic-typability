import FrontierResearch.LateCallLower

namespace FrontierResearch.LateCall
open Span Span.Tree SpineBound

theorem old {ts : List (Tree m)} {h : Fin m → Nat}
    (v : ∀ t, Added n ts t → t.Fits k h) (t) (e : At ts t) : t.Fits k h := by
  induction e with
  | entry w => exact v _ (.old w)
  | fn _ ih => exact ih.1
  | arg _ ih => exact ih.2.1
  | under _ ih => exact ih

theorem extra {ts : List (Tree m)} {h : Fin m → Nat} (c : LateCall.Covered n k ts)
    (v : ∀ t, Added n ts t → t.Fits k h) (e : At ts (.join f a))
    (p : needs n f 0) (z : (f.result k).2 ≠ 0) :
    f.lengthAt k h = a.lengthAt k h + (k+1) := by
  obtain ⟨y,d,w,l⟩ := locate p z
  obtain ⟨x,b⟩ := c f a y d e w l z
  have r := count w (old v f (.fn e))
  have u := gap b (old v)
  have t : h x = a.lengthAt k h + (k+1) := (v _ (.send e w l b)).2.2 rfl
  omega

theorem allInputs {ts : List (Tree m)} {h : Fin m → Nat} (c : LateCall.Covered n k ts)
    (v : ∀ t, Added n ts t → t.Fits k h) (t) (e : At ts t) :
    FitsMore k n h t := by
  induction t with
  | slot => trivial
  | later _ ih => exact ih (.under e)
  | join f a x y =>
    refine ⟨x (.fn e),y (.arg e),?_⟩
    intro p
    by_cases z : (f.result k).2 = 0
    · exact (old v _ e).2.2 z
    · exact extra c v e (p.resolve_left z) z

/-- There is no bound on nesting or call length. The syntactic
hypothesis asks for a pair at every late skipped argument. -/
theorem exact {ts : List (Tree m)} (pos : 2 ≤ n) (c : LateCall.Covered n k ts) :
    Typable n (program k ts) ↔ k+2 ≤ n ∨ Span.Quiet (edges n k ts) := by
  by_cases l : n ≤ k+1
  · constructor
    · exact fun d => .inr (necessary l d)
    · rintro (u | q)
      · omega
      obtain ⟨h,g,w,_⟩ := lengths q k 0
      have v : ∀ t, Added n ts t → t.Fits k h := by
        intro t a
        exact ofLinks fun i j d p => w i j d ⟨t,a,p⟩
      exact realize pos l g fun t e => allInputs c v t (.entry e)
  · have hi : k+2 ≤ n := by omega
    exact ⟨fun _ => .inl hi,fun _ => upper pos (.inl hi)⟩

end FrontierResearch.LateCall

import FrontierResearch.WidthExact

namespace FrontierResearch.SelfPath
open Term Blot Width

/-- An erased body of D has at most one application, with variable
children. This remains true even with reused free names. -/
inductive Short : Term → Prop where
  | bare : Short (.var i)
  | pair : Short (.app (.var i) (.var j))

theorem short (h : Thin 0 dup (.lam t)) : Short t := by
  cases h with
  | lam d =>
    cases d with
    | hole => exact .bare
    | app f x => cases f <;> cases x <;> exact .pair

theorem noSwap (h : Short t) (e : Exchange t u) : False := by
  cases h with
  | bare => cases e
  | pair =>
    cases e with
    | both l _ => cases l
    | left q | right q => cases q

theorem noCall (h : Short t) (e : Redirect.Call i d t) (l : 1 ≤ d) : False := by
  cases h with
  | bare => cases e
  | pair =>
    cases e with
    | one => omega
    | more a => cases a

theorem noPut (h : Short t) (e : Redirect.Put k i y v t u) (l : 1 ≤ k) : False := by
  induction e with
  | here q => exact noCall h q l
  | fn _ ih | arg _ ih => cases h; exact ih .bare
  | body => cases h

theorem noTarget (h : Short t) (e : Prefix.Target j k i y v t u) (l : 1 ≤ k) : False := by
  induction e with
  | here q => exact noCall h q (by omega)
  | fn _ ih | arg _ ih => cases h; exact ih .bare
  | body => cases h

theorem swap (f : Final t) (h : Thin 0 (.app dup t) s) (p : SwapStep n s u) : False := by
  cases p with
  | root _ v => cases h with | app l _ => exact noSwap (short l) v
  | fn q => cases h with
    | app l _ => obtain ⟨_,_,a⟩ := swapSite q; exact normal .dup l a
  | arg q => cases h with
    | app _ r => obtain ⟨_,_,a⟩ := swapSite q; exact normal f r a
  | body => cases h

theorem redirect (pos : 2 ≤ n) (f : Final t) (h : Thin 0 (.app dup t) s)
    (p : Redirect.Change n 0 s u) : False := by
  cases p with
  | root le _ _ v => cases h with | app l _ => exact noPut (short l) v (by omega)
  | fn q => cases h with
    | app l _ => obtain ⟨_,_,a⟩ := Blot.site q; exact normal .dup l a
  | arg q => cases h with
    | app _ r => obtain ⟨_,_,a⟩ := Blot.site q; exact normal f r a
  | body => cases h

theorem transfer (pos : 2 ≤ n) (f : Final t) (h : Thin 0 (.app dup t) s)
    (p : Prefix.Move n j 0 s u) : False := by
  cases p with
  | root le _ _ v => cases h with | app l _ => exact noTarget (short l) v (by omega)
  | fn q => cases h with
    | app l _ => obtain ⟨_,_,a⟩ := Width.site q; exact normal .dup l a
  | arg q => cases h with
    | app _ r => obtain ⟨_,_,a⟩ := Width.site q; exact normal f r a
  | body => cases h

end FrontierResearch.SelfPath

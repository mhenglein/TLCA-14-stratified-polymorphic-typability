import FrontierResearch.Input

namespace FrontierResearch.Contact.Early

/-- Work from the leaves. Even a newly exposed identity is consumed. -/
def strip : Term → Term
  | .var i => .var i
  | .lam b => .lam (strip b)
  | .app f u =>
    let g := strip f
    if g = .lam (.var 0) then strip u else .app g (strip u)

theorem stripOnce (t : Term) : strip (strip t) = strip t := by
  induction t with
  | var => rfl
  | lam t ih => simp only [strip,ih]
  | app f u l r =>
    rw [strip]
    split
    · exact r
    · rename_i ne; simp only [strip,l,r,if_neg ne]

end FrontierResearch.Contact.Early

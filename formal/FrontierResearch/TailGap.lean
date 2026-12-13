import FrontierResearch.TailPair
import FrontierResearch.RelayProof

namespace FrontierResearch.Tail
open Ty Term Uniform Relay

theorem faceOpen (t : Ty) : t.face.rightLen ≤ (openAt u d t).face.rightLen := by
  induction t generalizing d with
  | atom | ref => exact Nat.zero_le _
  | all _ ih => exact ih
  | arr a _ => exact lenOpen a

theorem domainGrowth (e : Γ[i]? = some a) (p : Deriv n Γ (.var i) b) :
    a.face.rightLen ≤ b.face.rightLen := by
  generalize v : Term.var i = t at p
  induction p with
  | var f =>
    cases v
    rw [e] at f
    cases f
    exact Nat.le_refl _
  | lam | app => cases v
  | gen _ _ ih => rw [face,rightLen,faceClose,lenClose]; exact ih e v
  | @inst _ _ b u _ _ _ ih => exact Nat.le_trans (ih e v) (faceOpen (u := u) (d := 0) b)

theorem delayReturns (i m : Nat) : ReturnCall i 0 m (delay i m) := by
  induction m generalizing i with
  | zero => exact .done .start
  | succ _ ih => exact .later (ih _)

/-- The returned variable may be applied to arbitrary arguments.
Only the excess of enclosing lambdas over arguments matters. -/
theorem excess (s : ReturnCall 0 k m b) (h : Reduced n Γ (.lam b) t q) :
    t.face.rightLen + (m+1) ≤ t.rightLen + k := by
  generalize e : Term.lam b = u at h
  induction h with
  | var | app => cases e
  | @lam a _ _ _ _ _ _ d =>
    cases e
    have y := (s.bound d.forget (a := a) rfl).1
    rw [face,rightLen]
    omega
  | gen _ _ _ ih =>
    rw [rightLen,face,rightLen,faceClose,lenClose,lenClose]
    exact ih e
  | inst h =>
    cases e
    exact (noOpenLambda h).elim

theorem gap (h : Reduced n Γ (first m) t q) :
    t.face.rightLen + (m+1) ≤ t.rightLen :=
  excess (delayReturns 0 m) h

theorem openAll (o : Opens n a b k) (c : Clean (.scope 0) Γ) (p : Reduced n Γ t a q) :
    ∃ r, Reduced n Γ t b r := by
  induction o generalizing q with
  | nil => exact ⟨_,p⟩
  | step h cu mu _ ih =>
    obtain ⟨_,d⟩ := p.elim c h cu mu
    exact ih d

/-- At the function occurrence the common input itself must be
longer than its own first domain by at least m+1. -/
theorem applied (ret : ReturnCall 0 k m x) (i : Reduced n Γ ident t q)
    (v : Reduced n Γ (.lam (.lam x)) t p)
    (c : Clean (.scope 0) Γ) (f : Reduced n (t :: Γ) (.var 0) (.arr a b) j) :
    a.face.rightLen + (m+1) ≤ b.rightLen + k := by
  obtain ⟨_,_,_,_,s,o,r,_⟩ := f.decompose
  cases s with
  | var e =>
    cases r
    have z := Option.some.inj (show some t = _ from e)
    subst_vars
    obtain ⟨_,l⟩ := openAll o c i
    obtain ⟨_,r⟩ := openAll o c v
    obtain ⟨_,use⟩ := bodyAt l
    obtain ⟨_,proj⟩ := bodyAt r
    exact Nat.le_trans (Nat.add_le_add_right (domainGrowth (a := a) rfl use.forget) _)
      (excess ret proj)

/-- No bound on n or normality is needed. The enclosing argument
can occur freely in the trailing applications. -/
theorem barrier (ret : ReturnCall 0 k m x) (pos : k < m)
    (d : Joint n dup ident (.lam (.lam x))) : False := by
  obtain ⟨Γ,t,_,c,f,i,v⟩ := d
  obtain ⟨_,g⟩ := normalize f c
  obtain ⟨_,l⟩ := normalize i c
  obtain ⟨_,r⟩ := normalize v c
  have clean := pruneClean (n := n) c
  obtain ⟨_,body⟩ := bodyAt g
  obtain ⟨_,_,_,_,s,_,_,_⟩ := body.decompose
  cases s with
  | app fn arg =>
    have le := applied ret l r clean fn
    have u := fromVariable fn (a := prune n some t) rfl
    have w := fromVariable arg (a := prune n some t) rfl
    rcases dichotomy l clean with small | balanced
    · have h := small _ u
      have x := (Feed.bound (Feed.start (i := 0)) arg.forget (a := prune n some t) rfl).1
      rw [face] at h
      omega
    · have x := balanced _ u
      have y := balanced _ w
      rw [Even,rightLen,face] at x
      rw [Even] at y
      omega

theorem impossible (pos : 1 ≤ m) (d : Joint n dup ident (constant m)) : False :=
  barrier (delayReturns 0 m) pos d

end FrontierResearch.Tail

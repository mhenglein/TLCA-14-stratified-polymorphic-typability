import FrontierResearch.Joint

namespace FrontierResearch.Tail
open Ty Term

/-- The two lengths are taken down result branches. In the second
case we first move into the very first domain, skipping quantifiers. -/
def Pair (a b : Ty) :=
  a.rightLen = b.rightLen ∧ a.face.rightLen = b.face.rightLen

def Even (t : Ty) := t.rightLen = t.face.rightLen + 1

theorem freeLength (e : ends x t) (σ : Nat → Ty) :
    (t.sub σ).rightLen = t.rightLen + (σ x).rightLen := by
  induction t with
  | atom => simp [ends] at e; subst x; simp [sub,rightLen]
  | ref => contradiction
  | all _ ih => exact ih e
  | arr _ _ _ ih => rw [sub,rightLen,ih e,rightLen]; omega

theorem localLength (e : internal d t) (σ : Nat → Ty) :
    (t.sub σ).rightLen = t.rightLen := by
  induction t generalizing d with
  | atom => contradiction
  | ref => rfl
  | all _ ih => exact ih e
  | arr _ _ _ ih => exact congrArg Nat.succ (ih e)

theorem opening {t : Ty} (c : t.ok (.scope d)) (p : Proper n σ) :
    openAt u d ((t.close x d).sub σ) = t.sub (put σ x u) := by
  induction t generalizing d with
  | atom y =>
    by_cases e : x = y
    · subst y; simp [Ty.close,sub,openAt,put]
    · simp [Ty.close,sub,e,put,(unchanged (weaken (p y).1 (Nat.zero_le d)) (u := u)).1]
  | ref i => simp [Ty.close,sub,openAt,Nat.ne_of_gt (show i < d from c)]
  | all _ ih => exact congrArg Ty.all (ih c)
  | arr _ _ l r => rw [close,sub,sub,openAt,l c.1,r c.2]

/-- Include arbitrary external substitutions so generalizations can
be peeled in the same induction, even with different openings. -/
def Use (n : Nat) (a b : Ty) :=
  ∃ σ u j, Proper n σ ∧ Opens n (a.sub σ) u j ∧ Pair u b

theorem peel (c : Closed t) (v : Use n (.all (t.close x 0)) b) : Use n t b := by
  obtain ⟨σ,u,j,p,o,h⟩ := v
  rw [sub] at o
  cases o with
  | nil =>
    obtain ⟨y,f⟩ := pickFresh [t.sub σ]
    have e := subGen (x := x) (i := 0) (y := y) (f _ List.mem_cons_self)
    refine ⟨_,_,_,p.put (x := x) (u := .atom y) True.intro True.intro,.nil,?_⟩
    rw [← e] at h
    simpa only [Pair,rightLen,face,faceClose,lenClose] using h
  | step _ cu mu o =>
    rw [opening c p] at o
    exact ⟨_,_,_,p.put cu mu,o,h⟩

/-- Every use of one identity type has a short first domain, or
every use has input and result of equal length. The disjunction is
outside the quantifiers over uses. -/
theorem dichotomy (i : Reduced n Γ ident t q) (c : Clean (.scope 0) Γ) :
    (∀ b, Use n t b → b.face.rightLen < t.rightLen) ∨
    (∀ b, Use n t b → Even b) := by
  generalize e : ident = v at i
  induction i with
  | var | app => cases e
  | @lam a _ _ b _ ca _ d =>
    cases e
    obtain ⟨l,f⟩ := Feed.bound (Feed.start (i := 0)) d.forget (a := a) rfl
    rcases terminal ca with z | ⟨x,z⟩
    · left
      rintro v ⟨σ,_,_,_,o,h⟩
      rw [sub] at o
      cases o
      rw [← h.2,face,localLength z,rightLen]
      omega
    · right
      rintro v ⟨σ,_,_,_,o,h⟩
      rw [sub] at o
      cases o
      obtain ⟨q,l⟩ := f x z
      rw [Even,← h.1,← h.2,face,rightLen,freeLength z,freeLength q,l]
      omega
  | gen _ _ d ih =>
    have z := d.forget.closed c
    rw [rightLen,lenClose]
    exact (ih c e).imp (fun k b h => k b (peel z h)) (fun k b h => k b (peel z h))
  | inst h =>
    cases e
    exact (Uniform.noOpenLambda h).elim

theorem fromVariable (d : Reduced n Γ (.var i) b q) (e : Γ[i]? = some a) : Use n a b := by
  obtain ⟨t,u,j,k,s,o,r,flag⟩ := d.decompose
  cases s with
  | var v =>
    rw [e] at v
    cases v
    refine ⟨atom,u,j,properAtom,by rwa [subId],?_⟩
    clear d o
    clear flag
    induction r with
    | nil => exact ⟨rfl,rfl⟩
    | step _ _ _ ih => simpa only [Pair,rightLen,face,faceClose,lenClose] using ih

end FrontierResearch.Tail

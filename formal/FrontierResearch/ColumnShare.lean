import FrontierResearch.ColumnDomain
import FrontierResearch.ColumnRun

namespace FrontierResearch.Column
open Term Ty Uniform Relay

/-- All typings of this spine still have the indicated input. -/
def AtSlot (n : Nat) (Γ : List Ty) (a : Ty) (r : Nat) (f : Term) :=
  ∀ {b}, Deriv n Γ f b → Slot a r b

theorem start (e : Γ[i]? = some t) (p : Slot a r t) (ca : Closed a) :
    AtSlot n Γ a r (.var i) := by
  intro b h
  generalize eq : Term.var i = u at h
  induction h with
  | var v => cases eq; rw [e] at v; cases v; exact p
  | lam | app => cases eq
  | gen fresh _ ih =>
    exact .box ((ih e eq).bind (p.fresh (fresh _ (List.mem_of_getElem? e))))
  | inst _ _ _ ih =>
    have s := ih e eq
    cases s with
    | box z => exact z.unbind ca

theorem advance (s : AtSlot n Γ a (r+1) f) (ca : Closed a)
    (fr : ∀ x, Clean (.fresh x) Γ → a.ok (.fresh x)) : AtSlot n Γ a r (.app f u) := by
  intro b h
  generalize eq : Term.app f u = w at h
  induction h with
  | var | lam => cases eq
  | app h _ =>
    cases eq
    cases s h with
    | skip p => exact p
  | gen fresh _ ih => exact .box ((ih s fr eq).bind (fr _ fresh))
  | inst _ _ _ ih =>
    have v := ih s fr eq
    cases v with
    | box z => exact z.unbind ca

theorem atInput (m : Nat) (l : List Bool) (s : AtSlot n Γ a l.length f) (ca : Closed a)
    (fr : ∀ x, Clean (.fresh x) Γ → a.ok (.fresh x)) : AtSlot n Γ a 0 (feed m f l) := by
  induction l generalizing f with
  | nil => exact s
  | cons _ _ ih => exact ih (advance s ca fr)

/-- Transfer just the last application, retaining every outer quantifier step. -/
theorem changeApp (h : Deriv n Γ (.app f u) b) (fr : ∀ x, Clean (.fresh x) Γ → Clean (.fresh x) Δ)
    (k : ∀ {v w}, Deriv n Γ f (.arr v w) → Deriv n Γ u v → Deriv n Δ (.app g y) w) :
    Deriv n Δ (.app g y) b := by
  generalize eq : Term.app f u = t at h
  induction h with
  | var | lam => cases eq
  | app p q => cases eq; exact k p q
  | gen fresh _ ih => exact .gen (fr _ fresh) (ih fr k eq)
  | inst _ cost cl ih => exact .inst (ih fr k eq) cost cl

theorem feedChange (m : Nat) (w : List Bool) (fr : ∀ x, Clean (.fresh x) Γ → Clean (.fresh x) Δ)
    (h : ∀ {b}, Deriv n Γ f b → Deriv n Δ g b)
    (d : ∀ j : Bool, ∀ {v}, Deriv n Γ (item m j) v → Deriv n Δ (item m j) v)
    (p : Deriv n Γ (feed m f w) t) : Deriv n Δ (feed m g w) t := by
  induction w generalizing f g with
  | nil => exact h p
  | cons j _ ih => exact ih (fun y => changeApp y fr (fun l r => .app (h l) (d j r))) p

theorem peel (m : Nat) (w : List Bool) (d : Deriv n Γ (feed m f w) b) :
    ∃ a, Deriv n Γ f a := by
  induction w generalizing f with
  | nil => exact ⟨_,d⟩
  | cons _ _ ih =>
    obtain ⟨_,h⟩ := ih d
    obtain ⟨_,_,y,_⟩ := appParts h
    exact ⟨_,y⟩

/-- Give the selected entry its compulsory type. Replace it by a fresh
variable, while plugging the actual selector into the function position. -/
theorem restoreCall (p : Slot a l.length t) (ca : Closed a) (c : Clean (.scope 0) Γ)
    (s : Deriv n Γ (wrap l.length (first w.length)) t)
    (h : Deriv n (t :: Γ) (feed m (.var 0) (l ++ j :: w)) b) :
    Deriv n Γ (item m j) a ∧
    Deriv n (a :: Γ) (route m l w (wrap l.length (first w.length)) (.var 0)) b := by
  rw [feedAppend,feed] at h
  have fresh : ∀ x, Clean (.fresh x) (t :: Γ) → a.ok (.fresh x) :=
    fun _ z => p.fresh (z t List.mem_cons_self)
  have fr : ∀ x, Clean (.fresh x) (t :: Γ) → Clean (.fresh x) (a :: Γ) := by
    intro x z y e
    rcases List.mem_cons.mp e with rfl | e
    · exact fresh _ z
    · exact z _ (List.mem_cons_of_mem _ e)
  have atZero : AtSlot n (t :: Γ) a 0 (feed m (.var 0) l) := atInput m l (start (i := 0) (Γ := t :: Γ) rfl p (n := n) ca) ca fresh
  have plug : ∀ j : Bool, ∀ {v}, Deriv n (t :: Γ) (item m j) v → Deriv n Γ (item m j) v := by
    intro j v d
    have q := d.plug s c
    rwa [(itemClosed _ _).keepSub (by simp)] at q
  constructor
  · obtain ⟨_,d⟩ := peel _ _ h
    obtain ⟨_,_,f,r⟩ := appParts d
    cases atZero f
    exact plug j r
  · refine feedChange m w fr ?_ ?_ h
    · intro v d
      apply changeApp d fr
      intro u y f _
      cases atZero f
      have z := (f.plug s c).shift (b := a) c
      rw [feedSub,subst,single] at z
      have move : ∀ (l : List Bool) (f : Term), (feed m f l).shift = feed m f.shift l := by
        intro l f
        induction l generalizing f with
        | nil => rfl
        | cons j l ih =>
          rw [feed,ih,shift,ren,(itemClosed _ _).keepRen (by simp)]
          rfl
      rw [move,shift,wrapRen _ (firstRen _)] at z
      exact .app z (.var rfl)
    · intro j v d
      have z := (plug j d).shift (b := a) c
      rwa [shift,(itemClosed _ _).keepRen (by simp)] at z

end FrontierResearch.Column

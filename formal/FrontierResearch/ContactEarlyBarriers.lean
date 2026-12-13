import FrontierResearch.ContactEarlyShape
import FrontierResearch.Spine
import FrontierResearch.Contract

namespace FrontierResearch.Contact.Early

theorem repeatsSound (h : repeats i t = true) : SelfCall i t := by
  induction t generalizing i with
  | var => contradiction
  | lam _ ih => exact .under (ih h)
  | app _ _ l r =>
    simp only [repeats,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ((⟨rfl,rfl⟩|u)|v)
    · exact .here
    · exact .left (l u)
    · exact .right (r v)

theorem quiet (h : FrontierResearch.Quiet i t) : calls i t = false := by
  induction t generalizing i with
  | var => rfl
  | lam _ ih => exact ih h
  | app _ _ l r => simp [calls,h.1,l h.2.1,r h.2.2]

theorem feedSound (h : feed i t = some k) : Feed i k t := by
  induction t generalizing k with
  | var =>
    simp only [feed] at h
    split at h
    · rename_i e
      cases e; cases h; exact .start
    · contradiction
  | lam => contradiction
  | app _ _ ih _ =>
    obtain ⟨j,u,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .push (ih u)

theorem profileSound (h : profile i t = some (p,k)) : ReturnCall i k p t := by
  induction t generalizing i p with
  | lam _ ih =>
    obtain ⟨⟨q,j⟩,u,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact .later (ih u)
  | var | app =>
    obtain ⟨j,u,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact .done (feedSound u)

theorem projection (s : ReturnCall i 0 p t) : t = delay i p := by
  generalize eq : 0 = k at s
  induction s with
  | done f =>
    cases eq
    cases f
    rfl
  | later _ ih => exact congrArg Term.lam (ih eq)

theorem blockedSound (s : SelfCall 0 m) (u : blocked n b = true) :
    ¬ Typable n (.app (.lam m) (.lam b)) := by
  intro h
  rw [blocked,Bool.or_eq_true] at u
  rcases u with l | r
  · obtain ⟨le,c⟩ := Bool.and_eq_true_iff.mp l
    have q := callsExcluded s (monotone (of_decide_eq_true le) h)
    rw [quiet q] at c
    contradiction
  cases e : profile 0 b with
  | none => simp [e] at r
  | some y =>
    obtain ⟨p,k⟩ := y
    have v := profileSound e
    simp only [e,decide_eq_true_eq] at r
    rcases r with ⟨rfl,l⟩ | ⟨l,u⟩
    · rw [projection v] at h
      exact projectionBarrier s l h
    · exact callBarrierLe s v l (monotone u h)

theorem localSound (a : localTest n f t = true) : ¬ Typable n (.app f t) := by
  cases f <;> cases t <;> try contradiction
  obtain ⟨m,b⟩ := Bool.and_eq_true_iff.mp a
  exact blockedSound (repeatsSound m) b

theorem barrierSound (a : barrier n t = true) : ¬ Typable n t := by
  induction t with
  | var => contradiction
  | lam _ ih => exact fun h => ih a h.body
  | app _ _ l r =>
    simp only [barrier,Bool.or_eq_true] at a
    rcases a with ((u|v)|w)
    · exact localSound u
    · exact fun h => l v h.function
    · exact fun h => r w h.argument

theorem contracts (h : step t = some u) : ∃ p, Beta t p u := by
  induction t generalizing u with
  | var => contradiction
  | lam _ ih =>
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p,b⟩ := ih e
    exact ⟨_,.body b⟩
  | app f a l r =>
    cases f with
    | lam => rw [step] at h; cases h; exact ⟨_,.root⟩
    | var | app =>
      rw [step] at h <;> try simp
      split at h
      · rename_i _ e
        cases h
        obtain ⟨p,b⟩ := l e
        exact ⟨_,.fn b⟩
      · obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨p,b⟩ := r e
        exact ⟨_,.arg b⟩

end FrontierResearch.Contact.Early

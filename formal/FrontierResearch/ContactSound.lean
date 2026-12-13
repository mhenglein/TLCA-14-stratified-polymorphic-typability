import FrontierResearch.ContactBack

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

/-- An unobserved source can answer anything. This default also
passes every inspection and agrees with every idle replay. -/
inductive Outcome (s : Board) : Nat → Ty → Prop where
  | rest : ¬Active s x → Outcome s x anyReply
  | free : post x star ∈ s → Outcome s x anyReply
  | tok : post x (token k) ∈ s → Outcome s x (.atom k)
  | pair : post x (call ks a b) ∈ s → Outcome s a A → Outcome s b B →
      Outcome s x (pack ks (.arr A B))

theorem Quiet.total (q : Quiet s) (x : Nat) : ∃ a, Outcome s x a := by
  induction q.stops x with
  | intro x _ ih =>
    by_cases h : Active s x
    · obtain ⟨u,m⟩ := h
      cases u with
      | token => exact ⟨_,.tok m⟩
      | star => exact ⟨_,.free m⟩
      | call ks a b =>
        obtain ⟨_,l⟩ := ih a (.left m)
        obtain ⟨_,r⟩ := ih b (.right m)
        exact ⟨_,.pair m l r⟩
    · exact ⟨_,.rest h⟩

theorem Outcome.closed (o : Outcome s x a) : Closed a := by
  induction o with
  | rest | free => exact Nat.zero_lt_succ _
  | tok => trivial
  | pair _ _ _ l r => exact packClosed _ ⟨l,r⟩

theorem Outcome.unique (p : Outcome s x a) (q : Quiet s) (t : Outcome s x b) :
    a = b := by
  induction p generalizing b with
  | rest h => cases t with
    | rest => rfl
    | tok m | pair m | free m => exact (h ⟨_,m⟩).elim
  | tok m | pair m | free m =>
    cases t with
    | rest h => exact (h ⟨_,m⟩).elim
    | tok u | pair u | free u =>
      cases q.agree m u
      all_goals first | rfl | (congr 2 <;> apply_assumption <;> assumption)

theorem Outcome.within (p : Outcome s x a) (t : ¬Leak s i d x) :
    depth i a ≤ d := by
  induction p generalizing d with
  | rest | free => exact Nat.zero_le _
  | @tok x j m =>
    by_cases g : i = j
    · subst j
      have h : d ≠ 0 := by rintro rfl; exact t (.hit m)
      simp [depth]; omega
    simp [depth,g]
  | @pair x ks a b A B m _ _ l r =>
    by_cases e : i ∈ ks
    · rw [depthIn e]; exact Nat.zero_le _
    rw [depthPack _ e]
    exact Batch.costLe.mpr ⟨l (fun h => t (.left m e h)),r (fun h => t (.right m e h))⟩

theorem Quiet.fits (q : Quiet s) (pos : 1 ≤ n) : Fits n s := by
  let v (x : Nat) := Classical.choose (q.total x)
  have p (x : Nat) : Outcome s x (v x) := Classical.choose_spec (q.total x)
  refine ⟨v,fun x => (p x).closed,?_⟩
  intro m h
  cases m with
  | post x u =>
    apply (p x).unique q
    cases u with
    | call _ a b => exact .pair h (p a) (p b)
    | star => exact .free h
    | token => exact .tok h
  | probe i d x => exact (p x).within (q.probes h)
  | transmit ks x y =>
    rw [Holds,(p x).unique q (.rest (q.asleep h))]
    exact anyTransfer pos (p y).closed
  | replay ks x r y =>
    obtain ⟨l,g⟩ := q.idle h
    rw [Holds,(p x).unique q (.rest l),(p y).unique q (.rest g)]
    rfl

theorem resting (ok : Safe s)
    (h : ¬ ∃ m t u, s.Perm (m :: t) ∧ Challenge u m t) : Quiet s := by
  classical
  refine ⟨ok,?_,?_,?_⟩
  · intro x u w l r
    apply Classical.byContradiction
    intro ne
    have live := (List.mem_erase_of_ne (a := post x u) (b := post x w) (by simp [ne])).mpr l
    exact h ⟨_,_,_,List.perm_cons_erase r,.clash live ne⟩
  · rintro ks x y l ⟨a,k⟩
    exact h ⟨_,_,_,List.perm_cons_erase l,.send ((List.mem_erase_of_ne (by simp)).mpr k)⟩
  · intro ks x r y l
    constructor
    · rintro ⟨a,k⟩
      exact h ⟨_,_,_,List.perm_cons_erase l,.copy (.inl ⟨a,(List.mem_erase_of_ne (by simp)).mpr k⟩)⟩
    · rintro ⟨a,k⟩
      exact h ⟨_,_,_,List.perm_cons_erase l,.copy (.inr ⟨a,(List.mem_erase_of_ne (by simp)).mpr k⟩)⟩

theorem Play.sound (pos : 1 ≤ n) (d : Nat) (s : Board) (h : Play n d s) : Fits n s := by
  induction d generalizing s with
  | zero => exact Quiet.fits h pos
  | succ d ih =>
    rw [Play] at h
    by_cases busy : ∃ m t u, s.Perm (m :: t) ∧ Challenge u m t
    · obtain ⟨m,t,u,e,k⟩ := busy
      obtain ⟨_,sz,_,f,a,p⟩ := (h.2 e k).take
      obtain ⟨v,c,w⟩ := ih _ p
      exact ⟨v ∘ f,fun _ => c _,(Valid.perm e).mpr (a.back pos sz k c w)⟩
    · exact (resting h.1 busy).fits pos

theorem Runs.sound (h : Runs n s) (pos : 1 ≤ n) : Fits n s := by
  obtain ⟨d,t⟩ := h
  exact Play.sound pos d _ t

end FrontierResearch.Contact

import FrontierResearch.BatchValue

namespace FrontierResearch.Batch
open Ty Msg Reply

/-- Reconstruct one value from the terminating inspections, using the
same spare atom at every silent endpoint. -/
inductive Outcome (s : Board) (spare : Nat) : Nat → Ty → Prop where
  | rest : ¬Active s x → Outcome s spare x (.atom spare)
  | tok : post x (token k) ∈ s → Outcome s spare x (.atom k)
  | pair : post x (call a b) ∈ s → Outcome s spare a A → Outcome s spare b B →
      Outcome s spare x (.arr A B)
  | hidden : post x (hideKey i a) ∈ s → Outcome s spare a A →
      Outcome s spare x (.all (A.close i 0))

theorem Quiet.total (q : Quiet s) (k x : Nat) : ∃ t, Outcome s k x t := by
  induction q.stops x with
  | intro x _ ih =>
    by_cases h : Active s x
    · obtain ⟨u,m⟩ := h
      cases u with
      | token => exact ⟨_,.tok m⟩
      | call a b =>
        obtain ⟨_,l⟩ := ih a (.input m)
        obtain ⟨_,r⟩ := ih b (.output m)
        exact ⟨_,.pair m l r⟩
      | hideKey i a =>
        obtain ⟨_,l⟩ := ih a (.inside m)
        exact ⟨_,.hidden m l⟩
    · exact ⟨_,.rest h⟩

theorem Outcome.closed (o : Outcome s k x a) : Closed a := by
  induction o with
  | rest | tok => trivial
  | pair _ _ _ l r => exact ⟨l,r⟩
  | hidden _ _ l => exact scopeClose l

theorem Outcome.unique (p : Outcome s k x a) (q : Quiet s) (t : Outcome s k x b) :
    a = b := by
  induction p generalizing b with
  | rest h => cases t with
    | rest => rfl
    | tok m | pair m | hidden m => exact (h ⟨_,m⟩).elim
  | tok m | pair m | hidden m =>
    cases t with
    | rest h => exact (h ⟨_,m⟩).elim
    | tok u | pair u | hidden u =>
      cases q.agree m u
      all_goals first | rfl | (congr 1 <;> first | apply_assumption; assumption | congr 1; apply_assumption; assumption)

theorem Outcome.within (p : Outcome s k x a) (e : i ≠ k) (t : ¬Leak s i d x) :
    depth i a ≤ d := by
  induction p generalizing d with
  | rest => simp [depth,e]
  | @tok x j m =>
    by_cases g : i = j
    · subst j
      have h : d ≠ 0 := by rintro rfl; exact t (.hit m)
      simp [depth]; omega
    simp [depth,g]
  | pair m _ _ l r =>
    exact costLe.mpr ⟨l (fun h => t (.input m h)),r (fun h => t (.output m h))⟩
  | @hidden x j a A m _ l =>
    by_cases g : i = j
    · subst j; simp [depth,ownClose]
    rw [depth,depthClose _ g]
    exact l fun h => t (.inside m g h)

theorem tallyPerm {s t : Board} (e : s.Perm t) (f : Msg → Nat) :
    (s.map f).sum = (t.map f).sum := by
  induction e with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap => simp; omega
  | trans _ _ l r => exact l.trans r

theorem Quiet.fits (q : Quiet s) : Fits s := by
  let k := (s.map Msg.key).sum + 1
  have spare {m} (h : m ∈ s) : Msg.key m ≠ k := by
    unfold k
    rw [tallyPerm (List.perm_cons_erase h),List.map_cons,List.sum_cons]
    omega
  let v (x : Nat) := Classical.choose (q.total k x)
  have p (x : Nat) : Outcome s k x (v x) := Classical.choose_spec (q.total k x)
  refine ⟨v,fun x => (p x).closed,?_⟩
  intro m h
  cases m with
  | post x u =>
    apply (p x).unique q
    cases u with
    | call a b => exact .pair h (p a) (p b)
    | hideKey i a => exact .hidden h (p a)
    | token => exact .tok h
  | probe i d x => exact (p x).within (spare h) (q.safe h)
  | replay i x r y =>
    obtain ⟨l,g⟩ := q.idle h
    change replace i (v r) (v x) = v y
    rw [(p x).unique q (.rest l),(p y).unique q (.rest g)]
    exact replaceMiss (by simp [depth,show i ≠ k from spare h])

theorem linkEq : link a b a = link a b b := by simp [link]

theorem inputEq : connect a b c d a = connect a b c d c := by
  unfold connect
  exact congrArg (link (link a c b) (link a c d)) (@linkEq a c)

theorem outputEq : connect a b c d b = connect a b c d d := linkEq

theorem newBound {m : Msg} (h : m ∈ s) : m.key < newKey s := by
  unfold newKey
  rw [tallyPerm (List.perm_cons_erase h),List.map_cons,List.sum_cons]
  omega

theorem Answer.back {P : (Nat → Nat) → Board → Prop} (good : ∀ f t, P f t → Fits t)
    (h : Answer P u m s) : Fits (m :: s) := by
  cases h with
  | @meet s x a b l r m ih =>
    obtain ⟨v,c,d⟩ := good _ _ ih
    let w := v ∘ connect l r a b
    have t : Valid w s := (validMove _ _ _).mp d
    have l1 : w l = w a := congrArg v inputEq
    have r1 : w r = w b := congrArg v outputEq
    refine ⟨w,fun _ => c _,validCons.mpr ⟨?_,t⟩⟩
    rw [Holds,read,l1,r1]
    exact t _ m
  | @intercept y r x i s ih =>
    obtain ⟨v,c,d⟩ := good _ _ ih
    let w := v ∘ link y r
    have q : Valid w (post x (token i) :: s) := (validMove _ _ _).mp d
    have e : w y = w r := congrArg v linkEq
    obtain ⟨f,g⟩ := validCons.mp q
    refine ⟨w,fun _ => c _,validCons.mpr ⟨?_,g⟩⟩
    rw [Holds,e,show w x = .atom i from f,replaceHit]
  | @pass s x y i r _ ih =>
    obtain ⟨v,c,d⟩ := good _ _ ih
    let w := v ∘ link y x
    have q : Valid w (probe i 0 x :: s) := (validMove _ _ _).mp d
    have e : w y = w x := congrArg v linkEq
    obtain ⟨f,g⟩ := validCons.mp q
    exact ⟨w,fun _ => c _,validCons.mpr ⟨(replaceMiss f).trans e.symm,g⟩⟩
  | calls _ ih =>
    obtain ⟨v,c,d⟩ := good _ _ ih
    simp only [validCons,Holds,read] at d
    obtain ⟨f,g,a,b,t⟩ := d
    refine ⟨v ∘ up,fun _ => c _,validCons.mpr ⟨?_,(validMove _ _ _).mp t⟩⟩
    simp only [Holds,Function.comp_apply,f,g,replace,sub]
    exact congr (congrArg Ty.arr a) b
  | @seals s x y j i r _ eq ih =>
    have ne : i ≠ j := by
      rw [eq]
      exact Nat.ne_of_lt (newBound (m := replay i x r y) (s := replay i x r y :: s) List.mem_cons_self)
    obtain ⟨v,c,d⟩ := good _ _ ih
    simp only [validCons,Holds,read] at d
    obtain ⟨f,g,a,b,t⟩ := d
    refine ⟨v ∘ up,fun _ => c _,validCons.mpr ⟨?_,(validMove _ _ _).mp t⟩⟩
    simp only [Holds,Function.comp_apply,f,g]
    exact congrArg Ty.all ((replaceBind _ ne a).trans (congrArg (Ty.close _ 0) b))
  | @compare s x i a j b m ih =>
    obtain ⟨v,c,d⟩ := good _ _ ih
    simp only [validCons,Holds,read,liftBoard,validMove] at d
    obtain ⟨f,g,a1,t⟩ := d
    have eq : v (up x) = .all ((v (up a)).close i 0) := t _ m
    rw [eq,depth] at g
    rw [f] at a1
    exact ⟨v ∘ up,fun _ => c _,validCons.mpr ⟨eq.trans (congrArg Ty.all
      ((compareKeys (c (up a)) (c (up b))).mpr ⟨g,a1⟩)),t⟩⟩

theorem resting (term : ∀ x, Acc (Next s) x)
    (safe : ∀ {i b x}, probe i b x ∈ s → ¬Leak s i b x)
    (h : ¬ ∃ m t u, s.Perm (m :: t) ∧ Challenge u m t) : Quiet s := by
  refine ⟨?_,?_,term,safe⟩
  · intro x u w l r
    apply Classical.byContradiction
    intro ne
    have live := (List.mem_erase_of_ne (a := post x u) (b := post x w) (by simp [ne])).mpr l
    exact h ⟨_,_,_,List.perm_cons_erase r,.clash live ne⟩
  · intro i x r y l
    constructor
    · rintro ⟨a,k⟩
      exact h ⟨_,_,_,List.perm_cons_erase l,.copy (.inl ⟨a,(List.mem_erase_of_ne (by simp)).mpr k⟩)⟩
    · rintro ⟨a,k⟩
      exact h ⟨_,_,_,List.perm_cons_erase l,.copy (.inr ⟨a,(List.mem_erase_of_ne (by simp)).mpr k⟩)⟩

theorem Play.sound (d : Nat) (s : Board) (h : Play d s) : Fits s := by
  induction d generalizing s with
  | zero => exact Quiet.fits h
  | succ d ih =>
    rw [Play] at h
    by_cases busy : ∃ m t u, s.Perm (m :: t) ∧ Challenge u m t
    · obtain ⟨m,t,u,e,k⟩ := busy
      obtain ⟨v,c,p⟩ := (h.2.2 e k).back (fun _ => ih)
      exact ⟨v,c,(validPerm e).mpr p⟩
    · exact (resting h.1 h.2.1 busy).fits

theorem Runs.sound (h : Runs s) : Fits s := by
  obtain ⟨d,t⟩ := h
  exact Play.sound d _ t

end FrontierResearch.Batch

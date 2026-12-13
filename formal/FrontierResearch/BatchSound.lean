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

def Msg.key : Msg → Nat
  | probe i _ _ | replay i _ _ _ => i
  | post _ _ => 0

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

theorem Runs.sound (h : Runs s) : Fits s := by
  induction h with
  | done q => exact q.fits
  | @move s f _ ih =>
    obtain ⟨v,c,d⟩ := ih
    exact ⟨v ∘ f,fun x => c _,(validMove _ _ _).mp d⟩
  | perm e _ ih =>
    obtain ⟨v,c,d⟩ := ih
    exact ⟨_,c,(validPerm e).mpr d⟩
  | intercept _ ih =>
    obtain ⟨v,c,d⟩ := ih
    simp only [validCons,Holds,read] at d
    exact ⟨v,c,validCons.mpr ⟨by simp only [Holds,d.1,replaceHit],d.2⟩⟩
  | pass _ ih =>
    obtain ⟨v,c,d⟩ := ih
    simp only [validCons,Holds] at d
    exact ⟨v,c,validCons.mpr ⟨replaceMiss d.1,d.2⟩⟩
  | calls _ _ ih =>
    obtain ⟨v,c,d⟩ := ih
    simp only [validCons,Holds,read] at d
    obtain ⟨f,g,a,b,t⟩ := d
    refine ⟨v,c,validCons.mpr ⟨?_,t⟩⟩
    simp only [Holds,f,g,replace,sub]
    exact congr (congrArg Ty.arr a) b
  | seals _ ne _ ih =>
    obtain ⟨v,c,d⟩ := ih
    simp only [validCons,Holds,read] at d
    obtain ⟨f,g,a,b,t⟩ := d
    refine ⟨v,c,validCons.mpr ⟨?_,t⟩⟩
    rw [Holds,f,g]
    exact congrArg Ty.all ((replaceBind _ ne a).trans (congrArg (Ty.close _ 0) b))
  | @compare s x i a z j b m _ ih =>
    obtain ⟨v,c,d⟩ := ih
    simp only [validCons,Holds,read] at d
    obtain ⟨f,g,a1,t⟩ := d
    have eq : v x = .all ((v a).close i 0) := t _ m
    rw [eq,depth] at g
    rw [f] at a1
    exact ⟨v,c,validCons.mpr ⟨eq.trans (congrArg Ty.all
      ((compareKeys (c a) (c b)).mpr ⟨g,a1⟩)),t⟩⟩

end FrontierResearch.Batch

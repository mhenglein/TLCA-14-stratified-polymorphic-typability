import FrontierResearch.BatchMachine
import FrontierResearch.Blocks

namespace FrontierResearch.Batch
open Ty Msg Reply

/-- Only the correctness proof uses these valuations. -/
abbrev Val := Nat → Ty
def Scoped (v : Val) := ∀ x, Closed (v x)
def replace (i : Nat) (r a : Ty) := a.sub (put atom i r)

def read (v : Val) : Reply → Ty
  | call a b => .arr (v a) (v b)
  | hideKey k a => .all ((v a).close k 0)
  | token i => .atom i

def Holds (v : Val) : Msg → Prop
  | post x u => v x = read v u
  | probe i d x => depth i (v x) ≤ d
  | replay i x r y => replace i (v r) (v x) = v y

def Valid (v : Val) (s : Board) := ∀ m ∈ s, Holds v m
def Fits (s : Board) := ∃ v, Scoped v ∧ Valid v s

@[simp] theorem validCons : Valid v (m :: s) ↔ Holds v m ∧ Valid v s := by
  simp [Valid]

theorem validPerm {s t : Board} (p : s.Perm t) : Valid v s ↔ Valid v t := by
  simp only [Valid,p.mem_iff]

theorem validMove (f : Nat → Nat) (s : Board) (v : Val) :
    Valid v (s.map (Msg.move f)) ↔ Valid (v ∘ f) s := by
  have go (m : Msg) : Holds v (m.move f) ↔ Holds (v ∘ f) m := by
    cases m with
    | post _ u => cases u <;> rfl
    | _ => rfl
  simp [Valid,go]

/-- Even the zero budget descends to a zero budget on both sides. -/
theorem costLe : forkCost a b ≤ d ↔ a ≤ d-1 ∧ b ≤ d-1 := by
  unfold forkCost
  split <;> omega

theorem freshOfZero {a : Ty} (h : depth i a ≤ 0) : a.ok (.fresh i) := by
  induction a with
  | atom j =>
    change i ≠ j
    intro z
    simp [depth,z] at h
  | ref => trivial
  | arr _ _ l r => exact ⟨l (costLe.mp h).1, r (costLe.mp h).2⟩
  | all _ ih => exact ih h

theorem replaceMiss (h : depth i a ≤ 0) : replace i r a = a :=
  (freshPut (freshOfZero h)).trans (subId _)

theorem replaceHit : replace i r (.atom i) = r := by
  simp [replace,sub,put]

theorem replaceBind (a : Ty) (ne : i ≠ j) (f : depth j r ≤ 0) :
    replace i r (a.close j d) = (replace i r a).close j d := by
  induction a generalizing d with
  | atom k =>
    by_cases a : i = k
    · subst k
      simp [close,Ne.symm ne,replace,sub,put,noClose (freshOfZero f)]
    by_cases b : j = k
    · subst k
      simp [close,replace,sub,put,ne]
    simp [close,replace,sub,put,a,b]
  | ref => rfl
  | arr _ _ l r => simpa only [close,replace,sub] using congr (congrArg Ty.arr (l (d := d))) (r (d := d))
  | all _ ih => exact congrArg Ty.all (ih (d := d+1))

theorem closeAfterOpen (a : Ty) (h : a.ok (.fresh i)) :
    (openAt (.atom i) d a).close i d = a := by
  induction a generalizing d with
  | atom k => exact noClose (a := .atom k) h
  | ref k => by_cases e : d = k <;> simp [openAt,close,e]
  | arr _ _ l r => simp only [openAt,close,l h.1,r h.2]
  | all _ ih => exact congrArg Ty.all (ih h)

/-- Two views of a sealed channel agree exactly after the second
observer's key is sent through the first one. -/
theorem compareKeys (c : Closed a) (cb : Closed b) :
    (a.close i 0 = b.close j 0) ↔
    depth j (a.close i 0) ≤ 0 ∧ replace i (.atom j) a = b := by
  constructor
  · intro e
    refine ⟨by simp only [e,ownClose,Nat.le_refl], ?_⟩
    have q := congrArg (openAt (.atom j) 0) e
    rw [betaClose c] at q
    rw [betaClose cb] at q
    exact q.trans (by
      have p : put atom j (.atom j) = atom := by
        funext x
        by_cases z : j = x <;> simp [put,z]
      rw [p,subId])
  · rintro ⟨h,rfl⟩
    have q := closeAfterOpen (d := 0) _ (freshOfZero h)
    rw [betaClose c] at q
    exact q.symm

end FrontierResearch.Batch

import FrontierResearch.UsedExact

namespace FrontierResearch.Width
open Term Hide Blot Switch Redirect

/-- Counts all arguments, including zero for the variable. -/
inductive Line (i : Nat) : Nat → Term → Prop where
  | head : Line i 0 (.var i)
  | more : Line i j t → Line i (j+1) (.app t u)

theorem line (h : Call i j t) : Line i (j+1) t := by
  induction h with
  | one => exact .more .head
  | more _ ih => exact .more ih

def Uniform (b i : Nat) : Term → Prop
  | .var _ => True
  | .lam t => Uniform b (i+1) t
  | .app f u => (∀ d, d < b → Line i d f → u = ident) ∧ Uniform b i f ∧ Uniform b i u

theorem same (h : Uniform (j+1) i t) : Same ident i t := by
  induction t generalizing i with
  | var => trivial
  | lam _ ih => exact ih h
  | app _ _ l r =>
    exact ⟨fun e => h.1 0 (Nat.zero_lt_succ _) (e.symm ▸ Line.head),l h.2.1,r h.2.2⟩

theorem outside (s : Scoped i t) : Uniform b i t := by
  have ban {i d : Nat} {f : Term} (m : Line i d f) : ¬ Scoped i f := by
    induction m with
    | head => exact Nat.lt_irrefl _
    | more _ ih => exact fun a => ih a.1
  induction t generalizing i with
  | var => trivial
  | lam _ ih => exact ih s
  | app _ _ l r => exact ⟨fun _ _ m => (ban m s.1).elim,l s.1,r s.2⟩

theorem long (w : Uniform b i f) (p : ∀ d, Line i d f → b ≤ d)
    (a : Scoped i u) :
    Uniform b i (.app f u) ∧ ∀ d, Line i d (.app f u) → b ≤ d := by
  refine ⟨⟨fun d e l => (Nat.not_le.mpr e (p d l)).elim,w,outside a⟩,?_⟩
  intro d h
  cases h with
  | more m => exact Nat.le_succ_of_le (p _ m)

theorem inputs (j k : Nat) (t : Term) : Uniform (j+1) 0 (Used.body j k t) := by
  have fill (m : Nat) : ∀ {f : Term} {l : Nat},
      Uniform (j+1) 0 f → (∀ d, Line 0 d f → l ≤ d) →
      Uniform (j+1) 0 (trail m f) ∧ ∀ d, Line 0 d (trail m f) → l+m ≤ d := by
    induction m with
    | zero => exact fun w p => ⟨w,p⟩
    | succ m ih =>
      intro f l w p
      have a : Uniform (j+1) 0 (.app f ident) :=
        ⟨fun _ _ _ => rfl,w,outside Nat.zero_lt_one⟩
      have q : ∀ d, Line 0 d (.app f ident) → l+1 ≤ d := by
        intro d e
        cases e with
        | more r => exact Nat.succ_le_succ (p _ r)
      have z := ih a q
      rw [trail]
      exact ⟨z.1,fun d h => by have := z.2 _ h; omega⟩
  obtain ⟨h,p⟩ := fill (j+1) (f := .var 0) (l := 0) trivial (fun _ _ => Nat.zero_le _)
  rw [Nat.zero_add] at p
  obtain ⟨v,q⟩ := long h p (u := dummy) (Nat.zero_lt_succ _)
  obtain ⟨a,e⟩ := fill k v q
  obtain ⟨g,r⟩ := long a (fun d m => by have := e d m;omega) (u := ident) Nat.zero_lt_one
  exact ⟨fun d l m => (Nat.not_le.mpr l (r d m)).elim,g,(long h p (payloadForm t).1).1⟩

/-- A short surviving call came from a literal spine of identities. -/
theorem original (s : Line i d u) (h : Thin (i+1) t u) (w : Uniform b i t) (l : d ≤ b) :
    Line i d t ∧ t = add ident (.var i) d := by
  induction s generalizing t with
  | head =>
    rw [bound h]
    exact ⟨.head,rfl⟩
  | more m ih =>
    cases h with
    | app f a =>
      obtain ⟨q,e⟩ := ih f w.2.1 (by omega)
      exact ⟨.more q,by rw [w.1 _ l q,e,add]⟩

end FrontierResearch.Width

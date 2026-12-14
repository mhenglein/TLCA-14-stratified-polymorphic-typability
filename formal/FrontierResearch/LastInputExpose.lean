import FrontierResearch.LastInputList

namespace FrontierResearch.LastInput
open Span Span.Tree Reserve Overlap Shell Opaque Relay Term

abbrev Seen (n k : Nat) (ts : List (Tree m)) (t : Tree m) :=
  Pool n m (fun _ => first k) (.lam (collect ts)) (t.term 0)

theorem source {ts : List (Tree m)} (e : t ∈ ts) : Seen n k ts t :=
  .see .start (listed e)

theorem initialCall (t : Tail m) (j) (f : Tree m) :
    Find (f.term 0) ((t.feed j f).term 0) := by
  induction j with
  | zero => exact .here
  | succ j ih => exact .fn ih

theorem change (t : Tail m) (j) (y : Fin m) (u : Tree m) :
    SomeUses y.val (u.term 0)
      ((t.feed j (.join (.slot y) t.start)).term 0)
      ((t.feed j (.join u t.start)).term 0) := by
  induction j with
  | zero => exact .fn .hit
  | succ j ih => exact .fn ih

theorem consume (t : Tail m) (x : Fin m) (l : j ≤ p) :
    Run ((t.feed j (.join (pad (p+1) (.slot x)) t.start)).term 0)
      (hold (p-j) (.var x.val)) := by
  induction j with
  | zero =>
    rw [Tail.feed,term,atPad]
    have b := Beta.root (b := (hold p (.var x.val)).shift) (u := t.start.term 0)
    rw [eraseArgument] at b
    exact .one b
  | succ j ih =>
    have h := ih (by omega)
    rw [show p-j = p-(j+1)+1 by omega,hold] at h
    have b := Beta.root (b := (hold (p-(j+1)) (.var x.val)).shift) (u := (t.arg j).term 0)
    rw [eraseArgument] at b
    exact h.fn.trans (.one b)

theorem expose {ts : List (Tail m)} {r y x : Fin m} (l : n ≤ p+2) (e : t ∈ ts) :
    Seen n (p+1) (before p r y x ts) (.join (.slot x) t.last) := by
  let b := before p r y x ts
  have a : Seen n (p+1) b (.join (.slot r) (.slot y)) := source (by simp [b,before,pair])
  have d : Seen n (p+1) b (.join (.slot r) (pad (p+1) (.slot x))) :=
    source (by simp [b,before,pair])
  have f : Seen n (p+1) b (t.long p y) :=
    source (List.mem_append_right _ (List.mem_map.mpr ⟨_,e,rfl⟩))
  have s := change t p y (pad (p+1) (.slot x))
  unfold Seen at d
  rw [term,atPad] at d
  rw [atPad] at s
  have h := consume t x (Nat.le_refl p)
  rw [Nat.sub_self,hold] at h
  refine .reduce (.transfer (r := r.val) (i := y.val) (d := p+1) (v := .var x.val)
    a d f r.isLt ⟨p+1,0,l,.nil⟩ y.isLt ⟨_,.refl _,?_⟩ l (.fn s)) h.fn
  exact Nat.le_of_eq (Redirect.arityFirst _).symm

theorem each {ts : List (Tail m)} {r y x : Fin m} (l : n ≤ p+2) (e : t ∈ after p r y x ts) :
    Seen n (p+1) (before p r y x ts) t := by
  rcases List.mem_append.mp e with h | h
  · exact source (List.mem_append_left _ h)
  obtain ⟨v,j,a⟩ := List.mem_flatMap.mp h
  simp only [Tail.split,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl | rfl
  · have f : Seen n (p+1) (before p r y x ts) (v.long p y) :=
      source (List.mem_append_right _ (List.mem_map.mpr ⟨_,j,rfl⟩))
    exact .see f (.fn (initialCall v p _))
  · exact expose l j

end FrontierResearch.LastInput

import FrontierResearch.MixedCloseFill

namespace FrontierResearch.MixedClose
open Span TailClose MixedLower

theorem fillAll {s : Fin m → Series} {ts : List (Tree m)}
    (pos : 1 ≤ n) (p0 : ∀ i, Present (s i)) (r : ∀ t ∈ ts, ∃ u, Read n s t u)
    {a : Table} (l : ∀ i, Good n (a i))
    (g : m ≤ b) (w : ∀ i : Fin m, a i.val = s i) :
    ∃ c : Table, Before b a c ∧ (∀ i, Good n (c i)) ∧ Fits n c (forest 0 b ts) := by
  induction ts generalizing b a with
  | nil => exact ⟨a,fun _ _ => rfl,l,by simp [Fits,forest]⟩
  | cons t ts ih =>
    obtain ⟨h,p⟩ := List.forall_mem_cons.mp r
    obtain ⟨_,v⟩ := h
    obtain ⟨c,f,x,_,y⟩ := fill pos p0 v l g w
    obtain ⟨d,f',x',y'⟩ := ih p x (show m ≤ b+size t by omega)
      (fun i => (f _ (by omega)).trans (w i))
    rw [forest]
    exact ⟨d,fun i o => (f' _ (by omega)).trans (f _ o),x',
      Fits.append.mpr ⟨y.keep (ranges t g (Nat.le_refl _)) f',y'⟩⟩

theorem recover {a : Table} (t : Tree m) (l : ∀ i, Good n (a i))
    (v : Fits n a (rules 0 b t)) : Read n (slots m a) t (a b) := by
  induction t generalizing b with
  | slot i => exact .slot (l _).1 ((fitsSlot i).mp v)
  | later t ih =>
    obtain ⟨p,q⟩ := (fitsLater t).mp v
    exact .later (l _).1 (ih q) p
  | join f t x y =>
    obtain ⟨p,q,u,w⟩ := (fitsJoin f t).mp v
    exact .join (l _).1 (x u) (y w) p q

theorem recoverAll {a : Table} (ts : List (Tree m)) (l : ∀ i, Good n (a i))
    (v : Fits n a (forest 0 b ts)) : ∀ t ∈ ts, ∃ u, Read n (slots m a) t u := by
  induction ts generalizing b with
  | nil => simp
  | cons t ts ih =>
    rw [forest,Fits.append] at v
    exact List.forall_mem_cons.mpr ⟨⟨_,recover t l v.1⟩,ih v.2⟩

theorem matching {ts : List (Tree m)} (pos : 1 ≤ n) :
    Possible n r ts ↔ Match n m r (forest 0 m ts) := by
  constructor
  · rintro ⟨s,h,w⟩
    let a (i : Nat) : Series := if l : i < m then s ⟨i,l⟩ else ⟨1,fun _ _ => False,fun _ => False⟩
    have z (i : Fin m) : a i.val = s i := by simp [a,i.isLt]
    have g (i) : Good n (a i) := by
      unfold a
      split
      next l =>
        have := ((h ⟨i,l⟩).1.room _ _ (h _).2).2
        exact ⟨(h _).1,by omega⟩
      · exact ⟨⟨fun _ _ f => f.elim,fun _ _ _ f => f.elim⟩,Nat.zero_lt_one⟩
    obtain ⟨c,f,p,q⟩ := fillAll pos (fun i => ⟨_,_,(h i).2⟩) w g (Nat.le_refl m) z
    exact ⟨c,p,fun i l => by rw [f _ l,z ⟨i,l⟩]; exact (h _).2,q⟩
  · rintro ⟨a,l,x,y⟩
    exact ⟨slots m a,fun i => ⟨(l _).1,x _ i.isLt⟩,recoverAll ts l y⟩

end FrontierResearch.MixedClose

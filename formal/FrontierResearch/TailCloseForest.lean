import FrontierResearch.TailCloseFill

namespace FrontierResearch.TailClose
open Span TailDemand

theorem fillAll {s : Fin m → Series} {ts : List (Tree m)}
    (r : ∀ t ∈ ts, ∃ u, Read n k s t u)
    {a : Assignment} (l : ∀ i, (a i).Long k)
    (g : m ≤ b) (w : ∀ i : Fin m, a i.val = s i) :
    ∃ c : Assignment, Before b a c ∧ (∀ i, (c i).Long k) ∧ Fits n c (forest k b ts) := by
  induction ts generalizing b a with
  | nil => exact ⟨a,fun _ _ => rfl,l,by simp [Fits,forest]⟩
  | cons t ts ih =>
    obtain ⟨h,p⟩ := List.forall_mem_cons.mp r
    obtain ⟨_,v⟩ := h
    obtain ⟨c,f,x,_,y⟩ := fill v l g w
    obtain ⟨d,f',x',y'⟩ := ih p x (show m ≤ b+size t by omega)
      (fun i => (f _ (by omega)).trans (w i))
    rw [forest]
    exact ⟨d,fun i o => (f' _ (by omega)).trans (f _ o),x',
      Fits.append.mpr ⟨y.keep (ranges t g (Nat.le_refl _)) f',y'⟩⟩

theorem recover {a : Assignment} (t : Tree m) (l : ∀ i, (a i).Long k)
    (v : Fits n a (rules k b t)) : Read n k (slots m a) t (a b) := by
  induction t generalizing b with
  | slot i => exact .slot (l _) ((fitsSlot i).mp v)
  | later t ih =>
    obtain ⟨p,q⟩ := (fitsLater t).mp v
    exact .later (l _) (ih q) p
  | join f t x y =>
    obtain ⟨p,q,u,w⟩ := (fitsJoin f t).mp v
    exact .join (l _) (x u) (y w) p q

theorem recoverAll {a : Assignment} (ts : List (Tree m)) (l : ∀ i, (a i).Long k)
    (v : Fits n a (forest k b ts)) : ∀ t ∈ ts, ∃ u, Read n k (slots m a) t u := by
  induction ts generalizing b with
  | nil => simp
  | cons t ts ih =>
    rw [forest,Fits.append] at v
    exact List.forall_mem_cons.mpr ⟨⟨_,recover t l v.1⟩,ih v.2⟩

theorem matching {ts : List (Tree m)} :
    Possible n k ts ↔ Match n m k (forest k m ts) := by
  constructor
  · rintro ⟨s,h,w⟩
    let a (i : Nat) : Series := if l : i < m then s ⟨i,l⟩ else ⟨k+1,fun _ => False⟩
    have z (i : Fin m) : a i.val = s i := by simp [a,i.isLt]
    have g (i) : (a i).Long k := by
      unfold a
      split
      · exact (h _).1
      · exact ⟨Nat.le_refl _, fun _ f => f.elim⟩
    obtain ⟨c,f,p,q⟩ := fillAll w g (Nat.le_refl m) z
    exact ⟨c,p,fun i l => by rw [f _ l,z ⟨i,l⟩]; exact (h _).2,q⟩
  · rintro ⟨a,l,x,y⟩
    exact ⟨slots m a,fun i => ⟨l _,x _ i.isLt⟩,recoverAll ts l y⟩

end FrontierResearch.TailClose

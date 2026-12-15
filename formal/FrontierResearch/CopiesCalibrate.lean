import FrontierResearch.CopiesRead

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- Each calibration uses one arrow for the read and the other
abstraction. The identity supplies the argument of this very arrow. -/
theorem calibrate (c : Ready (k+1) Γ) (s : Slot k Γ i p)
    (d : Present (k+1) Γ (probe k o i u))
    (len : ∀ a r, Deriv (k+1) (a::Γ) u.shift r → r.rightLen = h) :
    Measure (k+1) p.input h := by
  obtain ⟨a,b,_,_,g,id⟩ := application d
  obtain ⟨l,r⟩ := common c g
  obtain ⟨_,op⟩ := readArrow s c (g.trim c.trim) l
  obtain ⟨_,f⟩ := again c (g.trim c.trim) r
  obtain ⟨_,_,_,_,x,y⟩ := application (bodyCheck c f)
  obtain ⟨_,w⟩ := Redirect.lookupArrow x (p := a) rfl
  exact ⟨_,_,_,_,_,_,_,_,op,id,w,len _ _ y.forget⟩

structure Calibrated (k : Nat) (Γ : List Ty) (i : Nat) (p : Ty) : Prop extends Slot k Γ i p where
  choice : Choice p.input

theorem Calibrated.next (s : Calibrated k Γ i p) (c : Ready (k+1) Γ) (a : Ty) :
    Calibrated k (a::Γ) (i+1) p := ⟨s.toSlot.next c a,s.choice⟩

theorem calibrations (c : Ready (k+1) Γ) (e : Γ[i]? = some p)
    (v : Deriv (k+1) Γ (first k) p)
    (h : ∀ t ∈ checks k o i, Present (k+1) Γ t) :
    Calibrated k Γ i p := by
  obtain ⟨_,_,u⟩ := h _ List.mem_cons_self
  obtain ⟨w,m,_⟩ := slot c e (firstLocked v c.clean (Nat.le_refl _)).2 u.forget
  have s : Slot k Γ i p := ⟨e,v,w.closed c.clean⟩
  obtain ⟨_,p₀⟩ := again c m w
  obtain ⟨a,b,_,_,cl,tr,g,r⟩ := readLam p₀
  obtain ⟨_,_,_,_,f,_⟩ := application (SmallCalls.drop r (c.cons cl tr).clean).2
  obtain ⟨_,op⟩ := Redirect.lookupArrow f (p := a) rfl
  have len := Grow.exposed (.refl _) v c.clean
  rw [Redirect.arityFirst] at len
  refine ⟨s,dichotomy g cl op len ?_ ?_⟩
  · exact calibrate c s (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun a _ z => longVar (i := i+1) z (by exact e) len)
  · exact calibrate c s (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (fun a _ z => longDelay (i := i+1) z (by exact e) len)

/-- In the outer case a generic argument ends in a fresh free name. -/
theorem readOuter (c : Ready (k+1) Γ) (s : Calibrated k Γ i p)
    (h : ¬ Moves p.input.input) (d : Present (k+1) Γ (outer i t)) :
    ∃ a x, Ready (k+1) (a::Γ) ∧ Clean (.fresh x) Γ ∧ ends x a ∧ Present (k+1) (a::Γ) t := by
  obtain ⟨_,_,u⟩ := d
  obtain ⟨f,m,_⟩ := slot c s.found (s.lock c) u.forget
  obtain ⟨_,l⟩ := again c m f
  obtain ⟨a,_,_,_,cl,tr,g,z⟩ := readLam l
  obtain ⟨x,fr,last⟩ := marker g cl (s.choice.vary h)
  exact ⟨a,x,c.cons cl tr,fr,last,(SmallCalls.drop z (c.cons cl tr).clean).2⟩

/-- In the inner case the fresh name belongs to the parameter of
the actual function passed at the call, under any outer openings. -/
theorem readInner (c : Ready (k+1) Γ) (s : Calibrated k Γ i p)
    (h : Moves p.input.input) (d : Present (k+1) Γ (inner k o i t)) :
    ∃ a x, Ready (k+1) (a::Γ) ∧ Clean (.fresh x) Γ ∧ ends x a ∧ Present (k+1) (a::Γ) t := by
  obtain ⟨_,_,_,_,u,f⟩ := application d
  obtain ⟨_,op⟩ := readArrow s.toSlot c (u.trim c.trim) u.forget
  obtain ⟨a,_,_,_,cl,tr,g,z⟩ := readLam f
  obtain ⟨x,fr,last⟩ := marker g cl ((preserved op s.choice.head s.choice.domain).2.mpr h)
  exact ⟨a,x,c.cons cl tr,fr,last,(SmallCalls.drop z (c.cons cl tr).clean).2⟩

end FrontierResearch.Copies

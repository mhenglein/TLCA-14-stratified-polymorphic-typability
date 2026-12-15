import FrontierResearch.CopiesCalibrate

namespace FrontierResearch.Copies
open Ty Term Overlay

/-- A common answer cannot end in two distinct rigid names. -/
theorem conflict (c : Ready (k+1) Γ)
    (d : Present (k+1) Γ (gate k t v))
    (st : Feed i r t) (sv : Feed j s v)
    (u : Γ[i]? = some a) (w : Γ[j]? = some b)
    (x₁ : ends x a) (y₁ : ends y b) (ne : x ≠ y) : False := by
  obtain ⟨_,_,g⟩ := d
  obtain ⟨l,r⟩ := common c g
  exact ne (uniqueEnd ((st.bound l u).2 _ x₁).1 ((sv.bound r w).2 _ y₁).1)

theorem forbidPair (c : Ready (k+1) Γ)
    (s : Calibrated k Γ i p) (v : Calibrated k Γ j q)
    (d : Present (k+1) Γ (pairCheck k o i j))
    (h : ¬Moves p.input.input) (l : ¬Moves q.input.input) : False := by
  obtain ⟨a,_,ca,_,x,u⟩ := readOuter c s h d
  obtain ⟨b,y,cb,fr,z,w⟩ := readOuter ca (v.next c a) l u
  exact conflict cb w (i := 1) (j := 0) (.push .start) (.push .start)
    (a := a) (b := b) rfl rfl x z (x.fresh (fr a List.mem_cons_self))

theorem forbidEither (c : Ready (k+1) Γ)
    (s : Calibrated k Γ i p) (v : Calibrated k Γ j q)
    (d : Present (k+1) Γ (eitherCheck k o i j))
    (h : Moves p.input.input) (l : Moves q.input.input) : False := by
  obtain ⟨a,_,ca,_,x,u⟩ := readInner c s h d
  obtain ⟨b,y,cb,fr,z,w⟩ := readInner ca (v.next c a) l u
  exact conflict cb w (i := 1) (j := 0) .start .start
    (a := a) (b := b) rfl rfl x z (x.fresh (fr a List.mem_cons_self))

/-- When a parameter's input is unmarked, two calls to that
parameter cannot accept inputs with different terminal free names. -/
theorem rigidCall (e : Γ[j]? = some b)
    (z : ends x b) (f : Γ[i]? = some a)
    (p : 0 < a.rightLen) (u : ¬Moves a)
    (d : Present n Γ (.app (.var i) (.var j))) :
    ends x a.input := by
  obtain ⟨_,_,_,_,q,r⟩ := application d
  obtain ⟨_,op⟩ := Redirect.lookupArrow q f
  exact (still op p u).2 x (((Feed.start.bound r.forget e).2 x z).1)

theorem forbidFork (c : Ready (k+1) Γ)
    (s : Calibrated k Γ i p) (v : Calibrated k Γ j q) (w : Calibrated k Γ r z)
    (d : Present (k+1) Γ (forkCheck k o i j r))
    (h : ¬Moves p.input.input) (l : Moves q.input.input) (m : Moves z.input.input) : False := by
  obtain ⟨a,_,ca,_,x,u⟩ := readInner c v l d
  obtain ⟨b,_,cb,fr,y,g⟩ := readInner ca (w.next c a) m u
  obtain ⟨t,_,_,_,q₁,_⟩ := application g
  obtain ⟨left,right⟩ := common cb q₁
  have ps := (s.next c a).next ca b
  obtain ⟨_,op⟩ := readArrow ps.toSlot cb (q₁.trim cb.trim) left
  obtain ⟨pos,rw⟩ := preserved op s.choice.head s.choice.domain
  have no : ¬ Moves t := mt rw.mp h
  obtain ⟨_,body⟩ := again cb (q₁.trim cb.trim) right
  have ct := cb.cons (body.forget.closed cb.clean).1 (body.trim cb.trim).1
  obtain ⟨u₁,u₂⟩ := guarded ct (bodyCheck cb body)
  have e := rigidCall (j := 2) (i := 0) (b := a) (a := t) rfl x rfl pos no u₁
  have f := rigidCall (j := 1) (i := 0) (b := b) (a := t) rfl y rfl pos no u₂
  exact x.fresh (fr a List.mem_cons_self) (uniqueEnd e f)

end FrontierResearch.Copies

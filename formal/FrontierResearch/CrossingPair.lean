import FrontierResearch.CrossingScope
import FrontierResearch.CrossingDelay

namespace FrontierResearch.Crossing
open Term Ty Only Relay Switch Overlay

variable {s : Family α} {H U : α → Term}

def port (k r : Nat) (u : Term) := trail k (.app (.var r) u.shift.shift)

def pair (k l : Nat) (h u : Term) := Term.app (port k 1 h) (port l 0 u)

def both (k l j : Nat) (s : Family α) (H U : α → Term) :=
  Term.app (.lam (.app (.lam (s.fold j fun i => pair k l (H i) (U i))) (first l))) (first k)

theorem unshift (c : Ready n Γ) (p : Deriv n Γ (first k) b)
    (q : Deriv n (b::Γ) (first l) d)
    (h : Deriv n (d::b::Γ) u.shift.shift a) : Deriv n Γ u a := by
  have z := (h.plug q (List.forall_mem_cons.mpr ⟨p.closed c.clean,c.clean⟩)).plug p c.clean
  rwa [eraseArgument,eraseArgument] at z

theorem finishPair (c : Ready n Γ) (m : Trim n a) (p : Deriv n Γ (first k) b)
    (q : Deriv n (b::Γ) (first l) d)
    (z : Deriv n (d::b::Γ) (pair k l h u) a) : Deriv n Γ (.app h u) a := by
  have w := (z.plug q (List.forall_mem_cons.mpr ⟨p.closed c.clean,c.clean⟩)).plug p c.clean
  simp only [pair,port,subst,trailSub,eraseArgument] at w
  change Deriv n Γ (.app (trail k (.app (first k) h))
    (trail l (.app ((first l).subst (single (first k))) u))) a at w
  have eq : (first l).subst (single (first k)) = first l := by
    have y := eraseArgument (first l) (first k)
    rwa [shift,firstRen] at y
  rw [eq] at w
  exact run c m w ((deliver k h).fn.trans (deliver l u).arg)

/-- Read both endpoints of every edge. One surviving edge can then
carry both entire families. No missing cross-pair has to be supplied. -/
theorem gather (pos : 2 ≤ n) (j : Nat) (c : Ready n Γ) (m : Trim n a)
    (p : Deriv n Γ (first k) b) (q : Deriv n (b::Γ) (first l) d)
    (cp : Ready n (b::Γ)) (cq : Ready n (d::b::Γ)) (x : Locked n b) (y : Locked n d)
    (ds : s.All fun i => Deriv n (d::b::Γ) (pair k l (H i) (U i)) a) :
    Deriv n Γ (.app (s.fold j H) (s.fold j U)) a := by
  have hs : s.All fun i => Deriv n Γ (H i) b.input := by
    apply ds.mapAll
    intro i w
    obtain ⟨_,r⟩ := again cq m w
    obtain ⟨_,v⟩ := Overlap.shared (r := 1) (.fn (findTrail k .here)) r cq.clean rfl x
    exact unshift c p q v.forget
  have us : s.All fun i => Deriv n Γ (U i) d.input := by
    apply ds.mapAll
    intro i w
    obtain ⟨_,r⟩ := again cq m w
    obtain ⟨_,v⟩ := Overlap.shared (r := 0) (.arg (findTrail l .here)) r cq.clean rfl y
    exact unshift c p q v.forget
  obtain ⟨i,w⟩ := ds.pick
  have h := ((build pos j c.clean hs).shift c.clean).shift (b := d) cp.clean
  have u := ((build pos j c.clean us).shift c.clean).shift (b := d) cp.clean
  have r := Overlap.copyAt (r := 1) (.fn (copyTrail k .here)) w cq.clean rfl x h
  exact finishPair c m p q (Overlap.copyAt (r := 0) (.arg (copyTrail l .here)) r cq.clean rfl y u)

theorem scatter (pos : 2 ≤ n) (k l j : Nat) (c : Clean (.scope 0) Γ)
    (f : Closed (.arr r a)) (hs : s.All fun i => Deriv n Γ (H i) (.arr r a))
    (us : s.All fun i => Deriv n Γ (U i) r) : Deriv n Γ (both k l j s H U) a := by
  have p := monoFirst (n := n) k c f
  have cp := List.forall_mem_cons.mpr ⟨p.closed c,c⟩
  have q := monoFirst (n := n) l cp (a := r) f.1
  have cq := List.forall_mem_cons.mpr ⟨q.closed cp,cp⟩
  refine .app (.lam (p.closed c) (.app (.lam (q.closed cp) (build pos j cq ?_)) q)) p
  apply hs.zip us
  intro i h u
  exact .app (trailType pos k f (.app (.var rfl) ((h.shift c).shift cp)))
    (trailType pos l f.1 (.app (.var rfl) ((u.shift c).shift cp)))

theorem pairLocked (pos : 2 ≤ n) (le : n ≤ j+1) (x : n ≤ k+1) (y : n ≤ l+1) :
    Equal n (both k l j s H U) (.app (s.fold j H) (s.fold j U)) := by
  intro Γ a c m
  constructor
  · intro z
    obtain ⟨_,w⟩ := again c m z
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | app f p =>
      obtain ⟨_,v⟩ := bodyAt f
      have cp := c.cons (p.forget.closed c.clean) (p.trim c.trim)
      obtain ⟨_,_,_,_,inner,o',g',_⟩ := v.decompose
      cases inner with
      | app h q =>
        obtain ⟨_,t⟩ := bodyAt h
        have cq := cp.cons (q.forget.closed cp.clean) (q.trim cp.trim)
        have mt := t.trim cq.trim
        have ds := (read pos le cq mt).mp t.forget
        have r := gather pos j c mt p.forget q.forget cp cq
          (firstLocked p.forget c.clean x).2 (firstLocked q.forget cp.clean y).2 ds
        have restored := (Redirect.finish g' (Redirect.replay o' (r.shift c.clean))).plug p.forget c.clean
        rw [eraseArgument] at restored
        exact Redirect.finish g (Redirect.replay o restored)
  · intro z
    obtain ⟨_,w⟩ := again c m z
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | app h u =>
      have hs := (read pos le c (h.trim c.trim)).mp h.forget
      have us := (read pos le c (u.trim c.trim)).mp u.forget
      exact Redirect.finish g (Redirect.replay o
        (scatter pos k l j c.clean (h.forget.closed c.clean) hs us))

theorem insertPair (x : k+2 ≤ n) (y : l+2 ≤ n)
    (c : Clean (.scope 0) Γ) (z : Deriv n Γ (.app h u) a) :
    Deriv n (selector l::selector k::Γ) (pair k l h u) a := by
  have cp := List.forall_mem_cons.mpr ⟨selectorClosed k,c⟩
  have cq := List.forall_mem_cons.mpr ⟨selectorClosed l,cp⟩
  have a := (Relay.Insert.app (.copy (u := h.shift.shift)) (unchanged k 1 u.shift.shift)).replay
    ((z.shift c).shift cp) cq rfl x
  exact (Relay.Insert.app (unchanged l 0 _) .copy).replay a cq rfl y

theorem pairFree (pos : 2 ≤ n) (le : n ≤ j+1) (x : k+2 ≤ n) (y : l+2 ≤ n) :
    Equal n (both k l j s H U) (s.fold j fun i => .app (H i) (U i)) := by
  intro Γ a c m
  rw [read pos le c m]
  constructor
  · intro z
    obtain ⟨_,w⟩ := again c m z
    obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
    cases core with
    | app f p =>
      obtain ⟨_,v⟩ := bodyAt f
      have cp := c.cons (p.forget.closed c.clean) (p.trim c.trim)
      obtain ⟨_,_,_,_,inner,o',g',_⟩ := v.decompose
      cases inner with
      | app h q =>
        obtain ⟨_,t⟩ := bodyAt h
        have cq := cp.cons (q.forget.closed cp.clean) (q.trim cp.trim)
        have mt := t.trim cq.trim
        apply ((read pos le cq mt).mp t.forget).mapAll
        intro i d
        have r := finishPair c mt p.forget q.forget d
        have v := (Redirect.finish g' (Redirect.replay o' (r.shift c.clean))).plug p.forget c.clean
        rw [eraseArgument] at v
        exact Redirect.finish g (Redirect.replay o v)
  · intro ds
    have cp := List.forall_mem_cons.mpr ⟨selectorClosed k,c.clean⟩
    have cq := List.forall_mem_cons.mpr ⟨selectorClosed l,cp⟩
    have f := build pos j cq (ds.mapAll fun _ z => insertPair x y c.clean z)
    exact .app (.lam (selectorClosed k) (.app (.lam (selectorClosed l) f)
      (SmallCalls.anywhere l n _))) (SmallCalls.anywhere k n _)

/-- The raw terms on a side of the graph. Repetitions do not matter. -/
def endpoints (F : α → Term) (w : Term) : Family α → Prop
  | .tip i => F i = w
  | .join s t => endpoints F w s ∨ endpoints F w t

def covers (s : Family α) (F : α → Term) (t : Family β) (G : β → Term) :=
  ∀ w, endpoints F w s ↔ endpoints G w t

theorem atEndpoints (s : Family α) (F : α → Term) (P : Term → Prop) :
    (s.All fun i => P (F i)) ↔ ∀ w, endpoints F w s → P w := by
  induction s with
  | tip i => simp [Family.All,endpoints]
  | join _ _ l r =>
    rw [Family.All,l,r]
    simp only [endpoints,or_imp,forall_and]

theorem sameFold (pos : 2 ≤ n) (le : n ≤ j+1) (w : covers s H t K) :
    Equal n (s.fold j H) (t.fold j K) := by
  intro Γ a c m
  rw [read pos le c m,read pos le c m,
    atEndpoints s H (fun u => Deriv n Γ u a),atEndpoints t K (fun u => Deriv n Γ u a)]
  exact ⟨fun p z h => p z ((w z).mpr h),fun p z h => p z ((w z).mp h)⟩

theorem rewire (pos : 2 ≤ n) (le : n ≤ j+1) (x : n ≤ k+1) (y : n ≤ l+1)
    (f : covers s H t K) (g : covers s U t V) :
    Equal n (both k l j s H U) (both k l j t K V) := by
  have r := (sameFold pos le f).frame (.fn .hole (s.fold j U))
  have z := (sameFold pos le g).frame (.arg (t.fold j K) .hole)
  intro Γ a c m
  exact (pairLocked pos le x y c m).trans ((r c m).trans ((z c m).trans
    (pairLocked pos le x y c m).symm))

end FrontierResearch.Crossing

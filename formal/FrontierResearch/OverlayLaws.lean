import FrontierResearch.OverlayGate
import FrontierResearch.Joint

namespace FrontierResearch.Overlay
open Term Ty Only Relay

theorem Equal.trans (x : Equal n t u) (y : Equal n u v) : Equal n t v :=
  fun _ _ c m => (x c m).trans (y c m)

theorem congr (pos : 2 ≤ n) (le : n ≤ k+1) (x : Equal n t u) (y : Equal n v w) :
    Equal n (gate k t v) (gate k u w) := by
  intro Γ a c m
  rw [gateIff pos le c m, gateIff pos le c m, x c m, y c m]

theorem commute (pos : 2 ≤ n) (le : n ≤ k+1) :
    Equal n (gate k t u) (gate k u t) := by
  intro Γ a c m
  rw [gateIff pos le c m, gateIff pos le c m, and_comm]

theorem associate (pos : 2 ≤ n) (le : n ≤ k+1) :
    Equal n (gate k (gate k t u) v) (gate k t (gate k u v)) := by
  intro Γ a c m
  simp only [gateIff pos le c m, and_assoc]

theorem repeatOne (pos : 2 ≤ n) (le : n ≤ k+1) :
    Equal n (gate k t t) t := by
  intro Γ a c m
  rw [gateIff pos le c m, and_self]

theorem pull (pos : 2 ≤ n) (le : n ≤ k+1) :
    Equal n (gate k (guardTerm t v) u) (guardTerm (gate k t u) v) := by
  intro Γ a c m
  simp only [gateIff pos le c m, guardIff c m, and_right_comm]

theorem arrowOf (c : Ready n Γ) (m : Trim n a) (d : Deriv n Γ (.lam t) a)
    (z : a.leading = 0) : ∃ b r, a = Ty.arr b r := by
  obtain ⟨_,w⟩ := again c m d
  obtain ⟨_,_,_,_,core,x,y,_⟩ := w.decompose
  cases core with
  | lam =>
    cases x
    cases y with
    | nil => exact ⟨_,_,rfl⟩
    | step => cases z

theorem body (c : Ready n Γ) (m : Trim n (.arr a b)) (d : Deriv n Γ (.lam t) (.arr a b)) :
    Deriv n (a::Γ) t b := by
  obtain ⟨_,w⟩ := again c m d
  obtain ⟨_,p⟩ := bodyAt w
  exact p.forget

/-- The two abstractions use one common opening of the outer quantifiers. -/
theorem lambda (pos : 2 ≤ n) (le : n ≤ k+1) :
    Equal n (gate k (.lam t) (.lam u)) (.lam (gate k t u)) := by
  intro Γ a c m
  rw [gateIff pos le c m]
  constructor
  · rintro ⟨x,y⟩
    have ca := x.closed c.clean
    obtain ⟨r,z,o,g⟩ := Fixed.restore Γ m ca
    obtain ⟨cr,mr⟩ := o.keep ca m
    obtain ⟨_,_,rfl⟩ := arrowOf c mr (Fixed.readOpen o x) z
    exact Fixed.readClose g (.lam cr.1 (share pos k (c.cons cr.1 mr.1).clean
      (body c mr (Fixed.readOpen o x)) (body c mr (Fixed.readOpen o y))))
  · intro d
    have ca := d.closed c.clean
    obtain ⟨r,z,o,g⟩ := Fixed.restore Γ m ca
    obtain ⟨cr,mr⟩ := o.keep ca m
    obtain ⟨_,_,rfl⟩ := arrowOf c mr (Fixed.readOpen o d) z
    obtain ⟨x,y⟩ := (gateIff pos le (c.cons cr.1 mr.1) mr.2).mp (body c mr (Fixed.readOpen o d))
    exact ⟨Fixed.readClose g (.lam cr.1 x),Fixed.readClose g (.lam cr.1 y)⟩

theorem distribute (pos : 2 ≤ n) (le : n ≤ k+1) (c : Ready n Γ) (m : Trim n a)
    (d : Deriv n Γ (.app h (gate k u v)) a) :
    Deriv n Γ (gate k (.app h u) (.app h v)) a := by
  obtain ⟨_,w⟩ := again c m d
  obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
  cases core with
  | app f x =>
    obtain ⟨l,r⟩ := (gateIff pos le c (x.trim c.trim)).mp x.forget
    exact share pos k c.clean (Fixed.readClose g (Fixed.readOpen o (.app f.forget l)))
      (Fixed.readClose g (Fixed.readOpen o (.app f.forget r)))

theorem two (pos : 2 ≤ n) (le : n ≤ k+1) :
    Typable n (.app h (gate k u v)) ↔ Uniform.Joint n h u v := by
  constructor
  · rintro ⟨Γ,_,c,d⟩
    obtain ⟨_,w⟩ := normalize d c
    obtain ⟨_,_,_,_,core,_⟩ := w.decompose
    cases core with
    | app f x =>
      have cc := ready n c
      obtain ⟨l,r⟩ := (gateIff pos le cc (x.trim cc.trim)).mp x.forget
      exact ⟨_,_,_,cc.clean,f.forget,l,r⟩
  · rintro ⟨_,_,_,c,f,l,r⟩
    exact ⟨_,_,c,.app f (share pos k c l r)⟩

end FrontierResearch.Overlay

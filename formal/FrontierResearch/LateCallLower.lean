import FrontierResearch.LateCallExpose

namespace FrontierResearch.LateCall
open Span Span.Tree Reserve Overlap Shell Term Ty Word

abbrev Row (n k : Nat) (ts : List (Tree m)) (Γ : List Ty) (a : Nat → Ty) :=
  Inputs n m (fun _ => first k) Γ a ∧
  ∃ z p, Reduced n (env m a Γ) (.lam (collect ts)) z p

def heights (m : Nat) (a : Nat → Ty) (i : Fin m) := (a i.val).rightLen

theorem given {ts : List (Tree m)} (v : Row n k ts Γ a) :
    Given n k 0 (heights m a) (env m a Γ) := by
  intro i
  have w := v.1.supplier i.isLt
  rw [Overlap.lift,firstRen] at w
  exact ⟨_,lookup i.isLt,w,rfl⟩

theorem readAt {ts : List (Tree m)} (v : Row n k ts Γ a) (p : At ts t) :
    ∃ z q, Reduced n (env m a Γ) (t.term 0) z q := by
  obtain ⟨x,_,_,w⟩ := v
  exact common (site p n k) x w

theorem measureAt {ts : List (Tree m)} (l : n ≤ k+1) (v : Row n k ts Γ a)
    (t) (p : At ts t) : t.Fits k (heights m a) := by
  obtain ⟨_,_,w⟩ := readAt v p
  exact (measure l (given v) v.1.allClean w.forget).1

/-- A pair certifies its own length requirement. This is why the
distance d may be greater than the projection arity. -/
theorem delayed {ts : List (Tree m)} (l : n ≤ k+1) (v : Row n k ts Γ a)
    (p : Pair ts y d x) (u : n ≤ d+1) :
    Deriv n (env m a Γ) ((pad d (.slot x)).term 0) (a y.val) := by
  have c := v.1.allClean
  have z := gap p (measureAt l v)
  have g := (given v).long c x
  have len : d+1 ≤ (a y.val).rightLen := by
    unfold heights at z g
    omega
  obtain ⟨r,e,b⟩ := p
  obtain ⟨_,_,f⟩ := readAt v e
  obtain ⟨_,_,f'⟩ := readAt v b
  have lock := v.1.lock r.isLt ⟨k,0,l,.nil⟩
  obtain ⟨_,i⟩ := shared .here f c (lookup r.isLt) lock
  obtain ⟨_,j⟩ := shared .here f' c (lookup r.isLt) lock
  rw [atPad] at j ⊢
  exact recover u len c (lookup y.isLt)
    (v.1.allTrim _ (List.mem_of_getElem? (lookup y.isLt))) i j

theorem fit {ts : List (Tree m)} (l : n ≤ k+1) (v : Row n k ts Γ a)
    (p : Added n ts t) : t.Fits k (heights m a) := by
  cases p with
  | old e => exact measureAt l v _ (.entry e)
  | @send f b y d x e h u pair =>
    have c := v.1.allClean
    have g := v.1.allTrim
    obtain ⟨_,_,w⟩ := readAt v e
    obtain ⟨_,s,r⟩ := expose h x 0
    have w' := Overlap.replace (.fn s) w.forget (lookup y.isLt) (delayed l v pair u) c
    obtain ⟨_,q⟩ := stable c g (w.trim g) w'
    obtain ⟨_,r'⟩ := Relay.Run.fn (v := b.term 0) r
    obtain ⟨_,z⟩ := Overlap.run c g q r'
    exact (measure (t := .join (.slot x) b) l (given v) c z.forget).1

theorem necessary {ts : List (Tree m)} (l : n ≤ k+1)
    (d : Typable n (program k ts)) : Span.Quiet (edges n k ts) := by
  obtain ⟨Γ,a,z,p,x,w⟩ := unpack (m := m) (u := fun _ => first k) (b := .lam (collect ts)) d
  have v : Row n k ts Γ a := ⟨x,z,p,w⟩
  intro i e y
  have q := y.count (h := heights m a) fun _ _ _ ⟨_,s,r⟩ => r.count (fit l v s)
  omega

end FrontierResearch.LateCall

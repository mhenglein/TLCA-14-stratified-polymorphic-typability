import FrontierResearch.SquareType

namespace FrontierResearch.Square
open Term Hide Silent

/-- The four actual reductions preserve the answer in both directions
for arbitrary, possibly open, F and B, even with free variables in common. -/
theorem reverseFour (pos : 1 ≤ n) :
    Typable n (exposed f b) ↔ Typable n (.app (value f b) (value f b)) :=
  ⟨fun d => (separate pos).mpr (extract pos d),fun d => d.steps (expose f b)⟩

/-- Both active parameters occur exactly once, as heads of binary calls.
The list for each is measured from the root of its own body. -/
def Form (v : Term) :=
  Scoped 0 v ∧ Final v ∧ ∃ r, v = .lam (.lam r) ∧
    Uses 0 (.lam r) = [[.body,.fn,.arg,.body,.fn,.fn]] ∧
    Uses 0 r = [[.fn,.fn]]

theorem form (cf : Scoped 0 f) (cb : Scoped 0 b) (nf : Final f) (nb : Final b) :
    Form (value f b) := by
  have f0 : f.shift = f := cf.keepRen (by simp)
  have b0 : b.shift = b := cb.keepRen (by simp)
  let r := Term.app (.app (.var 0) (.lam (.app (.app (.var 2) (.var 0)) (.lam f)))) b
  have e : value f b = .lam (.lam r) := by
    simp only [value,body,shell,arm,Term.discard,f0,b0]
    rfl
  have lift {d t} (s : Scoped 0 t) : Scoped d t :=
    (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp s) (Nat.zero_le _))
  have a : Final (.lam (.app (.app (.var 2) (.var 0)) (.lam f))) :=
    ((Final.var.app .var rfl).app nf.lam rfl).lam
  rw [e]
  refine ⟨⟨⟨by simp [Scoped],⟨by simp [Scoped],by simp [Scoped]⟩,lift (d := 4) cf⟩,lift cb⟩,
    ((Final.var.app a rfl).app nb rfl).lam.lam,r,rfl,?_,?_⟩ <;>
    simp [r,Uses,outsideEmpty cf (Nat.zero_le _),outsideEmpty cb (Nat.zero_le _)]

def translate (t : Term) := value (payload t) ident

theorem image (t : Term) : Form (translate t) :=
  form (payloadForm t).1 Nat.zero_lt_one (payloadForm t).2.1 (.lam .var)

theorem ready (pos : 2 ≤ n) :
    Typable n (.app (payload t) ident) ↔ Typable n t :=
  ⟨unpack (by omega),fun h =>
    ⟨[],_,by simp [Clean],.app (payloadType pos h) (identityType n)⟩⟩

/-- One and the same closed normal form works for all orders from two up. -/
theorem square (pos : 2 ≤ n) :
    Typable n (.app (translate t) (translate t)) ↔ Typable n t :=
  (separate (by omega)).trans (ready pos)

theorem diagonal :
    Typable n (.app dup (translate t)) ↔ 3 ≤ n ∧ Typable n t := by
  rw [translate,shared]
  exact ⟨fun h => ⟨h.1,unpack (by have := h.1; omega) h.2⟩,
    fun h => ⟨h.1,(ready (by have := h.1; omega)).mpr h.2⟩⟩

theorem transfer (pos : 2 ≤ n) (p : Term → Prop)
    (test : ∀ v, Form v → (p v ↔ Typable n (.app v v))) (t : Term) :
    p (translate t) ↔ Typable n t :=
  (test _ (image t)).trans (square pos)

theorem transferShared (pos : 3 ≤ n) (p : Term → Prop)
    (test : ∀ v, Form v → (p v ↔ Typable n (.app dup v))) (t : Term) :
    p (translate t) ↔ Typable n t := by
  rw [test _ (image t),diagonal,and_iff_right pos]

theorem controls :
    Typable 2 (.app (translate ident) (translate ident)) ∧
    ¬ Typable 2 (.app dup (translate ident)) ∧ Typable 3 (.app dup (translate ident)) ∧
    Typable 1 (.app (value (.var 0) (.var 0)) (value (.var 0) (.var 0))) ∧
    Typable 2 (.app (translate (.var 4)) (translate (.var 4))) ∧
    ∀ n, ¬ Typable n (.app (translate (.app dup dup)) (translate (.app dup dup))) := by
  have i : Typable 2 ident := ⟨[],_,by simp [Clean],identityType 2⟩
  have v : Typable 1 (.var 4) := normalOne (k := 5) (.head (.var (by decide)))
  have openCall : Typable 1 (.app (.var 0) (.var 0)) :=
    normalOne (k := 1) (.head (.app (.var Nat.zero_lt_one) (.head (.var Nat.zero_lt_one))))
  refine ⟨(square (by decide)).mpr i,fun h => Nat.not_succ_le_self _ (diagonal.mp h).1,
    diagonal.mpr ⟨by decide,monotone (by decide) i⟩,(separate (by decide)).mpr openCall,
    (square (by decide)).mpr (monotone (by decide) v),?_⟩
  intro n h
  exact noLoop (n+2) ((square (by omega)).mp (monotone (by omega) h))

end FrontierResearch.Square

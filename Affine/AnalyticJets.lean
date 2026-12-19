module
public import Affine.LogShift

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Schanuel.JetBound
open PolyAction Matrix HolRing Filter Topology Module
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

open OAI.NumberTheory.Transcendence.Schanuel Groups MovingFlags
variable {B I K : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] {b : B → K} {c : E B} (g : K →+* HolOs c)

def partials {H : Type} (f : E B → H → ℂ) {l : ℕ} (w : Word B l) : E B → H → ℂ :=
  iterate (fun j h p i => diff j (fun q => h q i) p) f w

def normalized (y z : I → K) (t : K) (p q : E B) :=
  (ev g p t)⁻¹ • ((ev g q ∘ z) + shift g y p q - (ev g p ∘ z))

def jets (y z : I → K) (t : K) (D l : ℕ) (p : E B) :=
  Submodule.span ℂ (Set.range (fun w : Word B l =>
    partials (fun q => evalVec D (normalized g y z t p q)) w p))

theorem linear_deriv {J H : Type} [Fintype J] (M : Matrix H J ℂ)
    (f : ℂ → J → ℂ) (w : J → ℂ)
    (h : ∀ j, HasDerivAt (fun t => f t j) (w j) 0) (i : H) :
    HasDerivAt (fun t => (M *ᵥ f t) i) ((M *ᵥ w) i) 0 :=
  HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (h j).const_mul (M i j))

variable (hb : IsTranscendenceBasis ℚ b) (base : ∀ i, g (b i) = HolOs.coord c i)
    (δ : B → Derivation ℚ K K) (unit : ∀ i j, δ i (b j) = if i=j then 1 else 0)
    (y z : I → K) (ny : ∀ i, y i ≠ 0) (t : K) (nt : t ≠ 0)
include hb base unit ny

theorem translated_words {H : Type} (D : ℕ) {l : ℕ} (w : Word B l) :
    ∀ᶠ p in 𝓝 c, ∀ M : Matrix H (Mon I D) ℂ, ∀ᶠ q in 𝓝 p,
      partials (fun a => M *ᵥ evalVec D (ev g a ∘ z + shift g y p a)) w q =
        M *ᵥ translated g y p (column D δ y z w) q := by
  induction l with
  | zero =>
    filter_upwards [eventually_eventually_nhds.mpr (read_eval g D z)] with p hp M
    filter_upwards [hp] with q eq
    change _ = M *ᵥ (affMat D 1 _ *ᵥ (ev g q ∘ evalVec D z))
    rw [eq,affMat_mulVec_evalVec,one_mulVec]
    rfl
  | succ l ih =>
    have prev := ih (Fin.tail w)
    cases e : w 0 with
    | none =>
      simp only [partials,iterate,e,Option.elim,column] at prev ⊢
      exact prev
    | some j =>
      let v := column D δ y z (Fin.tail w)
      filter_upwards [prev,shift_step g hb base δ unit y ny j v] with p hp step M
      filter_upwards [eventually_eventually_nhds.mpr (hp M),step] with q hq hs
      funext i
      simp only [partials,column,iterate,e,Option.elim,diff]
      apply HasDerivAt.deriv
      apply (linear_deriv M (fun s => translated g y p v (line j q s))
        (translated g y p (nabla (δ j) y v) q) hs i).congr_of_eventuallyEq
      filter_upwards [(line_cont j q).eventually hq] with s he
      exact congrFun he i

omit hb base unit ny [Fintype B] [DecidableEq B] [CharZero K] in
theorem normalize (D : ℕ) (p q : E B) :
    undo D (ev g p t) (ev g p ∘ z) *ᵥ
      evalVec D (ev g q ∘ z + shift g y p q) = evalVec D (normalized g y z t p q) := by
  rw [undo,affMat_mulVec_evalVec,smul_mulVec,one_mulVec,normalized,smul_sub,sub_eq_add_neg]

include nt in
theorem derivative_word (D : ℕ) {l : ℕ} (w : Word B l) :
    ∀ᶠ p in 𝓝 c, partials (fun q => evalVec D (normalized g y z t p q)) w p =
      ev g p ∘ (undo D t z *ᵥ column D δ y z w) := by
  filter_upwards [translated_words (H:=Mon I D) g hb base δ unit y z ny D w,
    shift_zero g y ny,read_undo g D t nt z,read_mul g (undo D t z) (column D δ y z w)]
    with p hp h0 hu hm
  have eq := (hp (undo D (ev g p t) (ev g p ∘ z))).self_of_nhds
  simp only [normalize,translated,h0,affMat_one,one_mulVec] at eq
  rw [hm,hu]
  exact eq

include nt in
/-- For any presentation of the field test, its specialized kernel
is the actual complex partial-derivative span on the full coordinate base. -/
theorem identification (gen : Submodule.span K (Set.range δ) = ⊤)
    (D l : ℕ) (A : Matrix (Mon I D) (Mon I D) K)
    (test : A.mulVecLin.ker = jetPreimage y z t D l) :
    ∀ᶠ p in 𝓝 c, (A.map (ev g p)).mulVecLin.ker = jets g y z t D l p := by
  have eq := test.trans (normalized_span δ gen y z t nt D l)
  have ex := exactness (F:=𝓝 c) (ev g) (fun u h =>
    ⟨(along (u:=id) (tendsto_id.mono_left h)).comp g,fun _ => rfl⟩) A _ eq
  filter_upwards [ex,eventually_all.mpr fun w : Word B l =>
    derivative_word g hb base δ unit y z ny t nt D w] with p he all
  rw [he,jets,funext all]

end Schanuel.Base

#print axioms Schanuel.Base.partials
#print axioms Schanuel.Base.normalized
#print axioms Schanuel.Base.jets
#print axioms Schanuel.Base.linear_deriv
#print axioms Schanuel.Base.translated_words
#print axioms Schanuel.Base.normalize
#print axioms Schanuel.Base.derivative_word
#print axioms Schanuel.Base.identification

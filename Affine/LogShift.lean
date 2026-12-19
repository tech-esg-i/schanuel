module
public import Affine.ReadJet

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

def shift (y : I → K) (p q : E B) (i : I) :=
  -Complex.log (ev g q (y i) / ev g p (y i))

omit [DecidableEq I] [Fintype B] [DecidableEq B] [CharZero K] in
theorem shift_zero (y : I → K) (ny : ∀ i, y i ≠ 0) :
    ∀ᶠ p in 𝓝 c, shift g y p p = 0 := by
  filter_upwards [eventually_all.mpr fun i => read_inv g _ (ny i)] with p hp
  funext i
  simp [shift,div_self (hp i).1]

variable (hb : IsTranscendenceBasis ℚ b) (base : ∀ i, g (b i) = HolOs.coord c i)
    (δ : B → Derivation ℚ K K) (unit : ∀ i j, δ i (b j) = if i=j then 1 else 0)
    (y : I → K) (ny : ∀ i, y i ≠ 0)
include hb base unit ny

omit [DecidableEq I] in
theorem shift_deriv (j : B) :
    ∀ᶠ p in 𝓝 c, ∀ᶠ q in 𝓝 p, ∀ i,
      HasDerivAt (fun t => shift g y p (line j q t) i) (-(ev g q (dlog y (δ j) i))) 0 := by
  simp only [eventually_all]
  intro i
  let a := y i
  let d := δ j
  have prod : ∀ᶠ q in 𝓝 c, ev g q (dlog y d i) = ev g q (d a) / ev g q a := by
    have m : ∀ᶠ q in 𝓝 c, ev g q (d a * a⁻¹) = ev g q (d a) * ev g q (a⁻¹) :=
      Germ.coe_eq.mp (map_mul (realize g) (d a) (a⁻¹))
    filter_upwards [m,read_inv g a (ny i)] with q eq nz
    change ev g q (d a / a) = _
    rw [div_eq_mul_inv,eq,nz.2,div_eq_mul_inv]
  have data := ((read_inv g a (ny i)).and
    ((direction j g base hb d (unit j) a).and prod))
  filter_upwards [data,eventually_eventually_nhds.mpr data,
    (g a).holAt_rep.analyticAt.eventually_continuousAt] with p hp late cp
  have near : ∀ᶠ q in 𝓝 p, ev g q a / ev g p a ∈ Complex.slitPlane :=
    (cp.div_const (ev g p a)).eventually
      (Complex.isOpen_slitPlane.eventually_mem (by
        change ev g p a / ev g p a ∈ _
        rw [div_self hp.1.1]; exact Complex.one_mem_slitPlane))
  filter_upwards [near,late] with q hq h
  have sl : ((g a).rep ∘ line j q) 0 / ev g p a ∈ Complex.slitPlane := by
    rw [Function.comp_apply,line_zero]; exact hq
  have r := ((h.2.1.div_const (ev g p a)).clog sl).neg
  rw [Function.comp_apply,line_zero,div_div_div_cancel_right₀ hp.1.1] at r
  rw [h.2.2]
  exact r

def translated {D : ℕ} (p : E B) (v : Mon I D → K) (q : E B) :=
  affMat D 1 (shift g y p q) *ᵥ (ev g q ∘ v)

theorem shift_step (j : B) {D : ℕ} (v : Mon I D → K) :
    ∀ᶠ p in 𝓝 c, ∀ᶠ q in 𝓝 p, ∀ i, HasDerivAt
      (fun t => translated g y p v (line j q t) i)
      (translated g y p (nabla (δ j) y v) q i) 0 := by
  have h := (read_step g v (δ j) y).and
    (eventually_all.mpr fun i => direction j g base hb _ (unit j) (v i))
  filter_upwards [shift_deriv g hb base δ unit y ny j,eventually_eventually_nhds.mpr h]
    with p log hp
  filter_upwards [log,hp] with q du data i
  have t := moving_translation (fun t => shift g y p (line j q t))
    (ev g q ∘ dlog y (δ j)) du (fun t => ev g (line j q t) ∘ v)
    (ev g q ∘ δ j ∘ v) data.2 i
  rw [line_zero,← data.1] at t
  exact t

end Schanuel.Base

#print axioms Schanuel.Base.shift
#print axioms Schanuel.Base.shift_zero
#print axioms Schanuel.Base.shift_deriv
#print axioms Schanuel.Base.translated
#print axioms Schanuel.Base.shift_step

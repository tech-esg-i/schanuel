module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Order.Filter.Germ.Basic
public import Affine.GermLift
public import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Filter Topology Module
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
variable {B K : Type} [Fintype B] [DecidableEq B] [Field K] [CharZero K]
    {b : B → K} {c : B → ℂ}

abbrev E (B : Type) := B → ℂ

omit [DecidableEq B] [Fintype B] in
theorem rep_add (a b : HolOs c) : (a+b).rep =ᶠ[𝓝 c] fun p => a.rep p + b.rep p := by
  apply (holGerm_eq_iff (a+b).holAt_rep (a.holAt_rep.add b.holAt_rep)).mp
  rw [holGerm_add a.holAt_rep b.holAt_rep]
  simp

omit [DecidableEq B] [Fintype B] in
theorem rep_mul (a b : HolOs c) : (a*b).rep =ᶠ[𝓝 c] fun p => a.rep p * b.rep p := by
  apply (holGerm_eq_iff (a*b).holAt_rep (a.holAt_rep.mul b.holAt_rep)).mp
  rw [holGerm_mul a.holAt_rep b.holAt_rep]
  simp

/-- Evaluate the field on any family tending to the coordinate center. -/
def along {I : Type} {F : Filter I} {u : I → E B} (h : Tendsto u F (𝓝 c)) :
    HolOs c →+* Germ F ℂ where
  toFun a := ↑(a.rep ∘ u)
  map_one' := Germ.coe_eq.mpr ((holGerm_eq_iff (1:HolOs c).holAt_rep
    (show HolAt (fun _ : E B => (1:ℂ)) c from regAt_const)).mp (by simp) |>.comp_tendsto h)
  map_zero' := Germ.coe_eq.mpr ((holGerm_eq_iff (0:HolOs c).holAt_rep
    (show HolAt (fun _ : E B => (0:ℂ)) c from regAt_const)).mp (by simp) |>.comp_tendsto h)
  map_add' a b := Germ.coe_eq.mpr ((rep_add a b).comp_tendsto h)
  map_mul' a b := Germ.coe_eq.mpr ((rep_mul a b).comp_tendsto h)

def line (j : B) (p : E B) (t : ℂ) : E B := p + t • Pi.single j 1
omit [Fintype B] in
@[simp] theorem line_zero (j : B) (p : E B) : line j p 0 = p := by simp [line]
omit [Fintype B] in
theorem line_cont (j : B) (p : E B) : Tendsto (line j p) (𝓝 0) (𝓝 p) := by
  simpa using (show Continuous (line j p) by unfold line; fun_prop).tendsto (0:ℂ)

def diff (j : B) (f : E B → ℂ) (p : E B) := deriv (f ∘ line j p) 0
omit [Fintype B] in
theorem diff_congr (j : B) {f g : E B → ℂ} (e : f =ᶠ[𝓝 c] g) :
    diff j f =ᶠ[𝓝 c] diff j g := by
  filter_upwards [e.eventuallyEq_nhds] with p hp
  exact (hp.comp_tendsto (line_cont j p)).deriv_eq

theorem line_deriv (j : B) (a : HolOs c) :
    ∀ᶠ p in 𝓝 c, HasDerivAt (a.rep ∘ line j p) (diff j a.rep p) 0 := by
  filter_upwards [a.holAt_rep.analyticAt.eventually_analyticAt] with p hp
  apply DifferentiableAt.hasDerivAt
  exact (show DifferentiableAt ℂ a.rep (line j p 0) by simpa using hp.differentiableAt).comp _
    (by unfold line; fun_prop)

def realize (g : K →+* HolOs c) : K →+* Germ (𝓝 c) ℂ :=
  (along (u:=id) tendsto_id).comp g

omit [Fintype B] [DecidableEq B] in
theorem diff_unique {G : Type} [CommRing G] (f : K →+* G) (h : K →+ G)
    (prod : ∀ x y, h (x*y) = f x * h y + f y * h x)
    (hb : IsTranscendenceBasis ℚ b) (δ : Derivation ℚ K K)
    (equal : ∀ k, h (b k) = f (δ (b k))) (a : K) : h a = f (δ a) := by
  let : Algebra K G := f.toAlgebra
  let : Algebra ℚ G := (f.comp (algebraMap ℚ K)).toAlgebra
  have : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D : Derivation ℚ K G := Derivation.mk' h.toRatLinearMap prod
  let D' : Derivation ℚ K G := Derivation.mk' (f.toAddMonoidHom.toRatLinearMap.comp δ.toLinearMap)
    (by
      intro x y
      change f (δ (x*y)) = f x * f (δ y) + f y * f (δ x)
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul])
  have same : D = D' := Fields.deriv_ext hb equal
  exact DFunLike.congr_fun same a

theorem direction (j : B) (g : K →+* HolOs c)
    (coords : ∀ k, g (b k) = HolOs.coord c k)
    (hb : IsTranscendenceBasis ℚ b) (δ : Derivation ℚ K K)
    (unit : ∀ k, δ (b k) = if j=k then 1 else 0) (a : K) :
    ∀ᶠ p in 𝓝 c, HasDerivAt ((g a).rep ∘ line j p) ((g (δ a)).rep p) 0 := by
  let G := Germ (𝓝 c) ℂ
  let f := realize g
  let h : K →+ G := {
    toFun := fun x => ↑(diff j (g x).rep)
    map_zero' := by
      rw [map_zero]
      have e : (0:HolOs c).rep =ᶠ[𝓝 c] fun _ => (0:ℂ) :=
        (holGerm_eq_iff (0:HolOs c).holAt_rep regAt_const).mp (by simp)
      exact Germ.coe_eq.mpr ((diff_congr j e).trans (.of_forall fun p => by simp [diff,Function.comp_def]))
    map_add' := by
      intro x y
      rw [map_add]
      apply Germ.coe_eq.mpr
      apply (diff_congr j (rep_add (g x) (g y))).trans
      filter_upwards [line_deriv j (g x), line_deriv j (g y)] with p hx hy
      exact (hx.add hy).deriv }
  have prod : ∀ x y, h (x*y) = f x * h y + f y * h x := by
    intro x y
    change (↑(diff j (g (x*y)).rep) : Germ (𝓝 c) ℂ) = f x * h y + f y * h x
    rw [map_mul]
    apply Germ.coe_eq.mpr
    apply (diff_congr j (rep_mul (g x) (g y))).trans
    filter_upwards [line_deriv j (g x),line_deriv j (g y)] with p hx hy
    change diff j (fun q => (g x).rep q * (g y).rep q) p =
      (g x).rep p * diff j (g y).rep p + (g y).rep p * diff j (g x).rep p
    have hm := (hx.mul hy).deriv
    rw [Function.comp_apply,Function.comp_apply,line_zero,mul_comm (diff j (g x).rep p),add_comm] at hm
    exact hm
  have equal : ∀ k, h (b k) = f (δ (b k)) := by
    intro k
    change (↑(diff j (g (b k)).rep) : Germ (𝓝 c) ℂ) = f (δ (b k))
    rw [coords,unit]
    have e : (HolOs.coord c k).rep =ᶠ[𝓝 c] fun p => p k := rep_holGerm (regAt_apply _)
    rw [Germ.coe_eq.mpr (diff_congr j e)]
    split <;> rename_i he <;> simp only [map_zero,map_one] <;>
      apply Germ.coe_eq.mpr <;> exact .of_forall fun p => by
        simp [diff,Function.comp_def,line,he,Ne.symm]
  have eq : diff j (g a).rep =ᶠ[𝓝 c] (g (δ a)).rep := Germ.coe_eq.mp
    (diff_unique f h prod hb δ equal a)
  filter_upwards [line_deriv j (g a),eq] with p h₁ e
  rwa [← e]

end Schanuel.Base

#print axioms Schanuel.Base.E
#print axioms Schanuel.Base.rep_add
#print axioms Schanuel.Base.rep_mul
#print axioms Schanuel.Base.along
#print axioms Schanuel.Base.line
#print axioms Schanuel.Base.line_zero
#print axioms Schanuel.Base.line_cont
#print axioms Schanuel.Base.diff
#print axioms Schanuel.Base.diff_congr
#print axioms Schanuel.Base.line_deriv
#print axioms Schanuel.Base.realize
#print axioms Schanuel.Base.diff_unique
#print axioms Schanuel.Base.direction

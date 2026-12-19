module
public import Affine.CoordinateSheets

/-! A fixed polynomial with coefficients in the ring of polynomially
bounded integer sequences specializes to admissible integral polynomials
on all late sheets. Only the finitely many coefficients in the support
need checking, irrespective of how the coefficients vary. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1500000
open Filter Module Places Approximation Topology

namespace Chart

def bounded (r : ℕ → ℝ) (large : Tendsto r atTop atTop) : Subring (ℕ → ℤ) where
  carrier := {u | ∃ m : ℕ, ∀ᶠ i in atTop, ‖u i‖ ≤ r i ^ m}
  zero_mem' := ⟨0, .of_forall fun i => by simp⟩
  one_mem' := ⟨0, .of_forall fun i => by simp⟩
  neg_mem' := by
    rintro a ⟨m,hm⟩
    exact ⟨m,hm.mono fun i hi => by simpa using hi⟩
  add_mem' := by
    rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨max m n + 1,?_⟩
    filter_upwards [hm,hn,large.eventually (eventually_ge_atTop 2)] with i hi hj h
    have one : 1 ≤ r i := by linarith
    have ha := hi.trans (pow_le_pow_right₀ one (le_max_left m n))
    have hb := hj.trans (pow_le_pow_right₀ one (le_max_right m n))
    apply (norm_add_le (a i) (b i)).trans
    rw [pow_succ]
    have pos : 0 ≤ r i := by linarith
    nlinarith [pow_nonneg pos (max m n)]
  mul_mem' := by
    rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    filter_upwards [hm,hn] with i hi hj
    rw [Pi.mul_apply,norm_mul,pow_add]
    exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)

variable {r : ℕ → ℝ} {large : Tendsto r atTop atTop}

def atIndex (r : ℕ → ℝ) (large : Tendsto r atTop atTop) (i : ℕ) : bounded r large →+* ℤ :=
  (Pi.evalRingHom _ i).comp (bounded r large).subtype

theorem budget (u : bounded r large) :
    ∀ᶠ i in atTop, ‖atIndex r large i u‖ ≤ Real.exp (r i) := by
  obtain ⟨m,hm⟩ := u.property
  filter_upwards [hm,large.eventually (eventually_gt_atTop 0),
    ((Real.tendsto_exp_div_pow_atTop m).comp large).eventually (eventually_ge_atTop 1)]
    with i hi pos h
  exact hi.trans (by simpa using (le_div_iff₀ (pow_pos pos m)).mp h)

variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
variable (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)

def scale (i : ℕ) : ℝ := (S.k (v i) : ℝ)^S.ξ

include hv in
theorem grows : Tendsto (scale S v) atTop atTop :=
  (tendsto_rpow_atTop S.hξ.1).comp (tendsto_natCast_atTop_atTop.comp (S.scales.comp hv))

abbrev U := bounded (scale S v) (grows S v hv)
abbrev Poly := MvPolynomial T (U S v hv)
abbrev window (i : ℕ) := Metric.ball (x ∘ j) (S.r (v i))
abbrev Point (i : ℕ) := ↥(window S v i)
def atCenter (i : ℕ) : Point S v i := ⟨_, Metric.mem_ball_self (S.sheet (v i)).radius⟩

instance (i : ℕ) : PreconnectedSpace (Point S v i) :=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected

def realize (i : ℕ) (z : Point S v i) : Poly S v hv →+* ℂ :=
  (MvPolynomial.aeval (S.w (v i) z.val)).toRingHom.comp
    (MvPolynomial.map (atIndex _ (grows S v hv) i))

theorem gap (P : Poly S v hv) :
    ∀ᶠ i in atTop, ∀ a b : Point S v i, realize S v hv i a P = 0 ↔ realize S v hv i b P = 0 := by
  classical
  have coef : ∀ᶠ i in atTop, ∀ e ∈ P.support,
      ‖atIndex _ (grows S v hv) i (P.coeff e)‖ ≤ Real.exp (scale S v i) :=
    (eventually_all_finset _).mpr fun e _ => budget _
  filter_upwards [coef,(grows S v hv).eventually (eventually_ge_atTop (P.totalDegree : ℝ))]
    with i hc hd
  let f := atIndex _ (grows S v hv) i
  let Q := MvPolynomial.map f P
  have deg : Q.totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have bound (e) : ‖Q.coeff e‖ ≤ Real.exp (scale S v i) := by
    refine (congrArg (fun a : ℤ => ‖a‖) (MvPolynomial.coeff_map f P e)).le.trans ?_
    by_cases h : e ∈ P.support
    · exact hc _ h
    · have zero : P.coeff e = 0 := Classical.byContradiction fun k => h (MvPolynomial.mem_support_iff.mpr k)
      refine (congrArg (fun a : U S v hv => ‖f a‖) zero).le.trans ?_
      rw [map_zero,norm_zero]
      exact (Real.exp_pos _).le
  have ok := (S.sheet (v i)).gap Q ((Nat.cast_le.mpr deg).trans hd) bound
  have cont : Continuous (fun z : Point S v i => S.w (v i) z.val) :=
    continuousOn_iff_continuous_domRestrict.mp (S.sheet (v i)).analytic.continuousOn
  have cp : Continuous (fun z : Point S v i => MvPolynomial.aeval (S.w (v i) z.val) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C]; exact continuous_const
    | add _ _ h g => simp only [map_add]; exact h.add g
    | mul_X _ e h =>
      simp only [map_mul,MvPolynomial.aeval_X]
      exact h.mul ((continuous_apply e).comp cont)
  exact zero_pattern cp ⟨_,Real.exp_pos _,fun a => ok _ a.property⟩

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.bounded
#print axioms Schanuel.Sheet.Chart.atIndex
#print axioms Schanuel.Sheet.Chart.budget
#print axioms Schanuel.Sheet.Chart.scale
#print axioms Schanuel.Sheet.Chart.grows
#print axioms Schanuel.Sheet.Chart.U
#print axioms Schanuel.Sheet.Chart.Poly
#print axioms Schanuel.Sheet.Chart.window
#print axioms Schanuel.Sheet.Chart.Point
#print axioms Schanuel.Sheet.Chart.atCenter
#print axioms Schanuel.Sheet.Chart.realize
#print axioms Schanuel.Sheet.Chart.gap

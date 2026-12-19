module
public import Affine.OrbitPlane
public import Affine.PlaneRestriction

/-! The unscaled orbit matrix cuts out precisely the displacement equations
from torsion monomials. We work on the given sheet and keep its marking.
Only the return at the centre and the logarithm identities are needed. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.LogPlane
open OAI.NumberTheory.Transcendence.Schanuel
open Matrix Approximation OAI.NumberTheory.Transcendence.PolyAction
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)

theorem period_ne : τ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Transport at all dyadic levels detects a zero logarithm. -/
theorem dyadic_zero (v : ℂ) (h : ∀ d : ℕ, Complex.exp (v / 2^d) = 1) : v = 0 := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt ‖v‖ (by norm_num : (1:ℝ) < 2)
  have small : dist (v / 2^d) 0 < 1 := by
    rw [dist_zero_right,norm_div,norm_pow,Complex.norm_ofNat,div_lt_one (by positivity)]
    exact hd
  have e := Chart.branch small (show dist (0 : ℂ) 0 < 1 by simp)
  rw [h,Complex.exp_zero,div_one,Complex.log_one,sub_zero] at e
  exact (div_eq_zero_iff.mp e.symm).resolve_right (pow_ne_zero _ (by norm_num))

variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    {S : PolynomialGap.Family x j} {ι : Type} {z y : Option ι → T} {n R : ℕ}
    (s : Orbit.SheetOrbit S z y n R)

def matrix : Matrix (Option ι) (Pivots s.J) ℂ :=
  Matrix.of fun a b => (s.W a b : ℂ) / s.p

theorem pivots [DecidableEq ι] (b b' : Pivots s.J) :
    matrix s (Orbit.col s.J b) b' = if b = b' then 1 else 0 := by
  have hp : (s.p:ℂ) ≠ 0 := by exact_mod_cast s.pos.ne'
  by_cases e : b = b'
  · subst b'
    simp [matrix,s.pivot,hp]
  · simp [matrix,s.offdiag e,e]

theorem logs {A} (hA : A ∈ Metric.ball (x ∘ j) (S.r n)) :
    matrix s *ᵥ (s.L A ∘ Orbit.col s.J) = s.L A := by
  have hp : (s.p:ℂ) ≠ 0 := by exact_mod_cast s.pos.ne'
  funext i
  rw [mulVec,dotProduct]
  simp only [matrix,of_apply,Function.comp_apply,div_mul_eq_mul_div,← Finset.sum_div,
    ← s.logs hA, mul_div_cancel_left₀ _ hp]

variable [Fintype ι]

def equations (u : Option ι → ℂ) : Prop :=
  ∀ a : Option ι → ℤ, (∑ i, (a i : ℂ) * s.L (x ∘ j) i) = 0 →
    (∑ i, (a i : ℂ) * u i) = 0

/-- Apply the same integer product to both sides of one loop. The
automorphism need not commute with the complex exponential. -/
theorem orthogonal (a : Option ι → ℤ) (ha : (∑ i, (a i : ℂ) * s.L (x ∘ j) i) = 0)
    (b : Pivots s.J) : (∑ i, (a i : ℂ) * (s.W i b : ℂ)) = 0 := by
  classical
  apply mul_left_cancel₀ period_ne
  rw [mul_zero]
  apply dyadic_zero
  intro d
  obtain ⟨σ,_,e⟩ := s.loop (Pi.single b 1) d
  simp only [mulVec_single_one,Matrix.col_apply] at e
  let shifted := fun i => s.L (x ∘ j) i + τ * (s.W i b : ℂ)
  have prod (v : Option ι → ℂ) :
      Complex.exp ((∑ i, (a i : ℂ) * v i) / 2^d) =
        ∏ i, Complex.exp (v i / 2^d) ^ a i := by
    simp only [Finset.sum_div,mul_div_assoc,Complex.exp_sum,Complex.exp_int_mul]
  have move : σ (Complex.exp ((∑ i, (a i : ℂ) * shifted i) / 2^d)) =
      Complex.exp ((∑ i, (a i : ℂ) * s.L (x ∘ j) i) / 2^d) := by
    rw [prod shifted,prod (s.L (x ∘ j)),map_prod]
    simp only [map_zpow₀,shifted,e]
  have sum : (∑ i, (a i : ℂ) * shifted i) = τ * ∑ i, (a i : ℂ) * (s.W i b : ℂ) := by
    simp only [shifted,mul_add,Finset.sum_add_distrib,ha,zero_add,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [sum,ha,zero_div,Complex.exp_zero] at move
  exact σ.injective (move.trans (map_one σ).symm)

theorem characterization (u : Option ι → ℂ) :
    equations s u ↔ matrix s *ᵥ (u ∘ Orbit.col s.J) = u := by
  classical
  constructor
  · intro hu
    funext i
    let a : Option ι → ℤ := fun k =>
      (if i = k then (s.p : ℤ) else 0) -
        ∑ b, if Orbit.col s.J b = k then s.W i b else 0
    have row (v : Option ι → ℂ) :
        (∑ k, (a k : ℂ) * v k) =
          (s.p : ℂ) * v i - ∑ b, (s.W i b : ℂ) * v (Orbit.col s.J b) := by
      simp only [a,Int.cast_sub,Int.cast_sum,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [-Fintype.sum_option,Int.cast_ite,ite_mul]
    have rel := hu a (by rw [row,s.logs (Metric.mem_ball_self (S.sheet n).radius),sub_self])
    rw [row,sub_eq_zero] at rel
    have hp : (s.p : ℂ) ≠ 0 := by exact_mod_cast s.pos.ne'
    rw [mulVec,dotProduct]
    simp only [matrix,of_apply,Function.comp_apply,div_mul_eq_mul_div,← Finset.sum_div,
      ← rel, mul_div_cancel_left₀ _ hp]
  · intro hu a ha
    have pair (v : Pivots s.J → ℂ) : (∑ i, (a i : ℂ) * (matrix s *ᵥ v) i) = 0 := by
      simp only [matrix,of_apply,mulVec,dotProduct,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro b _
      calc
        _ = ((∑ i, (a i : ℂ) * (s.W i b : ℂ)) / s.p) * v b := by
          rw [Finset.sum_div,Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [orthogonal s a ha,zero_div,zero_mul]
    simpa only [hu] using pair (u ∘ Orbit.col s.J)

/-- The value of the integer row on the non-period coordinates. -/
def phase (r : ι → ℤ) (v : Option ι → ℂ) := ∑ i, (r i : ℂ) * v (some i)

/-- A single positive power trivializes the monomial on the entire sheet. -/
def torsion (r : ι → ℤ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ A ∈ Metric.ball (x ∘ j) (S.r n),
    (∏ i, S.w n A (y (some i)) ^ r i) ^ q = 1

def groupEquations (u : Option ι → ℂ) : Prop :=
  ∀ r : ι → ℤ, torsion (S:=S) (y:=y) (n:=n) r →
    phase r u = (phase r (s.L (x ∘ j)) / τ) * u none

theorem phase_exp (r : ι → ℤ) {A} (hA : A ∈ Metric.ball (x ∘ j) (S.r n)) :
    Complex.exp (phase r (s.L A)) = ∏ i, S.w n A (y (some i)) ^ r i := by
  rw [phase,Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul,s.exponential hA]

/-- The displacement coordinate at the period slot is a−1. Clearing
the order of the monomial gives an integral relation including this slot. -/
theorem kummer (u : Option ι → ℂ) :
    groupEquations s u ↔ matrix s *ᵥ (u ∘ Orbit.col s.J) = u := by
  have hc : x ∘ j ∈ Metric.ball (x ∘ j) (S.r n) := Metric.mem_ball_self (S.sheet n).radius
  rw [← characterization]
  constructor
  · intro hu a ha
    let r := a ∘ some
    have relation {A} (hA : A ∈ Metric.ball (x ∘ j) (S.r n)) :
        phase r (s.L A) = -(a none : ℂ) * τ := by
      have eq := (characterization s (s.L A)).mpr (logs s hA) a ha
      rw [Fintype.sum_option,s.period hA,add_comm,add_eq_zero_iff_eq_neg,← neg_mul] at eq
      exact eq
    have ht : torsion (S:=S) (y:=y) (n:=n) r := by
      refine ⟨1,Nat.one_pos,?_⟩
      intro A hA
      rw [pow_one,← phase_exp s r hA,relation hA,← Int.cast_neg,
        Complex.exp_int_mul,Complex.exp_two_pi_mul_I,_root_.one_zpow]
    rw [Fintype.sum_option]
    change (a none : ℂ) * u none + phase r u = 0
    rw [hu r ht,relation hc,mul_div_cancel_right₀ _ period_ne,neg_mul,add_neg_cancel]
  · rintro hu r ⟨q,hq,power⟩
    have eq : Complex.exp ((q : ℂ) * phase r (s.L (x ∘ j))) = Complex.exp 0 := by
      rw [Complex.exp_nat_mul,phase_exp s r hc,power _ hc,Complex.exp_zero]
    obtain ⟨k,(hk : (q : ℂ) * phase r (s.L (x ∘ j)) = 0 + k * τ)⟩ :=
      Complex.exp_eq_exp_iff_exists_int.mp eq
    rw [zero_add] at hk
    let a : Option ι → ℤ := fun i => i.elim k (fun b => -((q:ℤ) * r b))
    have row (v : Option ι → ℂ) :
        (∑ i, (a i : ℂ) * v i) = (k : ℂ) * v none - (q : ℂ) * phase r v := by
      rw [Fintype.sum_option]
      simp only [a,Option.elim_none,Option.elim_some,Int.cast_neg,Int.cast_mul,
        Int.cast_natCast,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,
        phase,Finset.mul_sum,mul_assoc]
    have he := hu a (by rw [row,s.period hc,hk,sub_self])
    rw [row,sub_eq_zero] at he
    apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne')
    rw [← he,← mul_assoc (q : ℂ) _ (u none),← mul_div_assoc,hk,
      mul_div_cancel_right₀ _ period_ne]

/-- Restriction to the orbit matrix computes the vanishing ideal on
the open group itself, including the nonzero scalar condition. -/
theorem ideal (D : ℕ) (f : Poly.Space (Option ι) D) :
    f ∈ LinearMap.ker (Poly.restrict (matrix s) D) ↔
      ∀ u : Option ι → ℂ, groupEquations s u → 1 + u none ≠ 0 → f (evalVec D u) = 0 := by
  classical
  rw [Poly.ideal_on_group (matrix s) f none none (fun b => pivots s none b)]
  constructor
  · intro h u hu hn
    specialize h (u ∘ Orbit.col s.J)
    rw [(kummer s u).mp hu] at h
    exact h hn
  · intro h v hv
    refine h _ ?_ hv
    rw [kummer]
    have eq : (matrix s *ᵥ v) ∘ Orbit.col s.J = v := by
      funext b
      simp [-Fintype.sum_option,mulVec,dotProduct,pivots]
    rw [eq]

/-- The logarithms are determined by the sheet and the given base point. -/
def marking (S : PolynomialGap.Family x j) (z y : Option ι → T) (n : ℕ)
    (i : Option ι) : ℂ :=
  x (z i) + Complex.log (S.w n (x ∘ j) (y i) / Complex.exp (x (z i)))

omit [Fintype ι] in
theorem marked : s.L (x ∘ j) = marking S z y n := by
  have hc : x ∘ j ∈ Metric.ball (x ∘ j) (S.r n) := Metric.mem_ball_self (S.sheet n).radius
  have near : Real.exp (-((S.k n:ℝ)^(1 + S.ξ/2))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0 < S.k n by have := S.k_large n; omega)) _))
  funext i
  have h := Chart.branch ((s.close hc i).trans_lt near) (show dist (x (z i)) (x (z i)) < 1 by simp)
  rw [s.exponential hc] at h
  rw [marking,h,add_comm,sub_add_cancel]

variable {R' : ℕ} (s' : Orbit.SheetOrbit S z y n R')

/-- The choice of pivots and denominator does not affect the equations. -/
theorem independent (u : Option ι → ℂ) : groupEquations s u ↔ groupEquations s' u := by
  unfold groupEquations
  rw [marked s,marked s']

theorem ideal_independent (D : ℕ) :
    LinearMap.ker (Poly.restrict (matrix s) D) =
      LinearMap.ker (Poly.restrict (matrix s') D) := by
  ext f
  rw [ideal,ideal]
  refine forall_congr' fun u => ?_
  rw [independent s s' u]

end Schanuel.Sheet.LogPlane

#print axioms Schanuel.Sheet.LogPlane.period_ne
#print axioms Schanuel.Sheet.LogPlane.dyadic_zero
#print axioms Schanuel.Sheet.LogPlane.matrix
#print axioms Schanuel.Sheet.LogPlane.pivots
#print axioms Schanuel.Sheet.LogPlane.logs
#print axioms Schanuel.Sheet.LogPlane.equations
#print axioms Schanuel.Sheet.LogPlane.orthogonal
#print axioms Schanuel.Sheet.LogPlane.characterization
#print axioms Schanuel.Sheet.LogPlane.phase
#print axioms Schanuel.Sheet.LogPlane.torsion
#print axioms Schanuel.Sheet.LogPlane.groupEquations
#print axioms Schanuel.Sheet.LogPlane.phase_exp
#print axioms Schanuel.Sheet.LogPlane.kummer

#print axioms Schanuel.Sheet.LogPlane.ideal
#print axioms Schanuel.Sheet.LogPlane.independent
#print axioms Schanuel.Sheet.LogPlane.ideal_independent

#print axioms Schanuel.Sheet.LogPlane.marking
#print axioms Schanuel.Sheet.LogPlane.marked

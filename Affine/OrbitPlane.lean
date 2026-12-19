module
public import Affine.FineSheets

@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

namespace Chart
open Orbit
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable {ι : Type} {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {J : Finset ι} {η c : ℝ}
    (ℓ : K → T) (P : ScalePacket good y z i₀ J η c)

def plane : Matrix (Option ι) (Pivots J) ℂ :=
  Matrix.of fun a b => (P.W a b : ℂ) / P.p

theorem pivots [DecidableEq ι] (b b' : Pivots J) :
    plane P (col J b) b' = if b = b' then 1 else 0 := by
  have hp : (P.p:ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  by_cases e : b = b'
  · subst b'
    simp [plane,P.pivot,hp]
  · simp [plane,P.offdiag e,e]

def onPlane (u : Option ι → ℂ) : Prop :=
  plane P *ᵥ (u ∘ col J) = u

theorem onPlane_of_rel (u : Option ι → ℂ)
    (rel : ∀ i, (P.p:ℂ) * u i = ∑ b, (P.W i b : ℂ)*u (col J b)) : onPlane P u := by
  have hp : (P.p:ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  funext i
  rw [mulVec,dotProduct]
  simp only [plane,of_apply,Function.comp_apply,div_mul_eq_mul_div,← Finset.sum_div,
    ← rel, mul_div_cancel_left₀ _ hp]

variable {n : ℕ}

/-- The logarithm is the principal logarithm of the ratio. The bound
two is already smaller than π, at every scale. -/
theorem branch {a b r : ℂ} (ha : dist a r < 1) (hb : dist b r < 1) :
    Complex.log (Complex.exp a / Complex.exp b) = a-b := by
  have h : ‖a-b‖ < 2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right a b r]
  have k := abs_le.mp (Complex.abs_im_le_norm (a-b))
  rw [← Complex.exp_sub,Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]

def displacement (A B : Fin m → ℂ) (a : Option ι) : ℂ :=
  (S.w n B (ℓ (z a)) - S.w n A (ℓ (z a)) -
    Complex.log (S.w n B (ℓ (y a)) / S.w n A (ℓ (y a)))) / S.w n A (ℓ (z none))

theorem orbit_plane (h : FromOrbit S ℓ n P) :
    ∃ L : (Fin m → ℂ) → Option ι → ℂ,
      P.L = (fun σ : Arch => L (σ ∘ x ∘ j)) ∧
      (∀ i, AnalyticOnNhd ℂ (fun A => L A i) (Metric.ball (x ∘ j) (S.r n))) ∧
      ∀ A ∈ Metric.ball (x ∘ j) (S.r n),
        (∀ i, Complex.exp (L A i) = S.w n A (ℓ (y i))) ∧
        onPlane P (L A) ∧ onPlane P (S.w n A ∘ ℓ ∘ z) ∧
        ∀ B ∈ Metric.ball (x ∘ j) (S.r n),
          onPlane P (displacement (y:=y) (z:=z) (n:=n) S ℓ A B) := by
  obtain ⟨R,s,e,hp,hw,hl,_⟩ := h
  subst J
  have w := eq_of_heq hw
  have transfer (u : Option ι → ℂ)
      (r : ∀ i, (s.p:ℂ) * u i = ∑ b, (s.W i b:ℂ) * u (col s.J b)) : onPlane P u := by
    refine onPlane_of_rel P u fun i => ?_
    rw [hp,w]
    push_cast
    rw [mul_assoc,r,Finset.mul_sum]
    simp [mul_assoc]
  have logs (A) (ha : A ∈ Metric.ball (x ∘ j) (S.r n)) :=
    transfer (s.L A) (s.logs ha)
  have vals (A) (ha : A ∈ Metric.ball (x ∘ j) (S.r n)) :=
    transfer (S.w n A ∘ ℓ ∘ z) (s.algebraic ha)
  refine ⟨s.L,hl,s.analytic,fun A ha => ⟨s.exponential ha,logs A ha,vals A ha,?_⟩⟩
  intro B hb
  have near : Real.exp (-((S.k n:ℝ)^(1 + S.ξ/2))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < S.k n by have := S.k_large n; omega)) _))
  have sub (a) : Complex.log (S.w n B (ℓ (y a)) / S.w n A (ℓ (y a))) = s.L B a - s.L A a := by
    rw [← show Complex.exp (s.L B a) = S.w n B (ℓ (y a)) from s.exponential hb a,
      ← show Complex.exp (s.L A a) = S.w n A (ℓ (y a)) from s.exponential ha a]
    exact branch ((s.close hb a).trans_lt near) ((s.close ha a).trans_lt near)
  have minus {a b} (ha : onPlane P a) (hb : onPlane P b) : onPlane P (a-b) := by
    change plane P *ᵥ (a ∘ col s.J - b ∘ col s.J) = _
    rw [mulVec_sub, show plane P *ᵥ (a ∘ col s.J) = a from ha,
      show plane P *ᵥ (b ∘ col s.J) = b from hb]
  have fact := minus (minus (vals B hb) (vals A ha)) (minus (logs B hb) (logs A ha))
  let u := ((S.w n B ∘ ℓ ∘ z) - (S.w n A ∘ ℓ ∘ z)) - (s.L B - s.L A)
  have eq : displacement (y:=y) (z:=z) (n:=n) S ℓ A B =
      (S.w n A (ℓ (z none)))⁻¹ • u := by
    funext a
    rw [displacement,sub,div_eq_inv_mul]; rfl
  rw [eq]
  change plane P *ᵥ ((S.w n A (ℓ (z none)))⁻¹ • (u ∘ col s.J)) = _
  rw [mulVec_smul,show plane P *ᵥ (u ∘ col s.J) = u from fact]

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.plane
#print axioms Schanuel.Sheet.Chart.pivots
#print axioms Schanuel.Sheet.Chart.onPlane
#print axioms Schanuel.Sheet.Chart.onPlane_of_rel
#print axioms Schanuel.Sheet.Chart.branch
#print axioms Schanuel.Sheet.Chart.displacement
#print axioms Schanuel.Sheet.Chart.orbit_plane
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.FromOrbit
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar

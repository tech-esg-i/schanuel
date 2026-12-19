module
public import Affine.AnalyticJets

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Schanuel.JetBound
open PolyAction Matrix HolRing Filter Topology Module
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

open OAI.NumberTheory.Transcendence.Schanuel Groups MovingFlags

open Polynomial
variable {X K : Type} [Field K] [CharZero K] {u : Ultrafilter X}

def tends (a : UltraGerm u ℂ) (b : ℂ) :=
  ∃ f : X → ℂ, seqGerm u f = a ∧ Tendsto f u (𝓝 b)

theorem tends.add {a b : UltraGerm u ℂ} {x y : ℂ} (h : tends a x) (k : tends b y) :
    tends (a+b) (x+y) := by
  obtain ⟨f,rfl,hf⟩ := h
  obtain ⟨g,rfl,hg⟩ := k
  exact ⟨_,rfl,hf.add hg⟩

theorem tends.mul {a b : UltraGerm u ℂ} {x y : ℂ} (h : tends a x) (k : tends b y) :
    tends (a*b) (x*y) := by
  obtain ⟨f,rfl,hf⟩ := h
  obtain ⟨g,rfl,hg⟩ := k
  exact ⟨_,rfl,hf.mul hg⟩

theorem tends.nonzero {a : UltraGerm u ℂ} {x : ℂ} (h : tends a x) (ne : x ≠ 0) : a ≠ 0 := by
  obtain ⟨f,rfl,hf⟩ := h
  intro e
  have eq : ∀ᶠ n in u, f n = 0 := Germ.coe_eq.mp e
  obtain ⟨i,hi,bad⟩ := (eq.and (hf.eventually (eventually_ne_nhds ne))).exists
  exact bad hi

omit [CharZero K] in
theorem tends_eval (a : K →+* UltraGerm u ℂ) (i : K →+* ℂ)
    (h : ∀ y, tends (a y) (i y)) {x : K} {v : UltraGerm u ℂ}
    (hx : tends v (i x)) (P : K[X]) : tends (P.eval₂ a v) (i (P.eval x)) := by
  induction P using Polynomial.induction_on with
  | C y => simp only [eval₂_C,eval_C]; exact h _
  | add p q hp hq =>
    rw [eval₂_add,eval_add,map_add]
    exact hp.add hq
  | monomial n y ih =>
    rw [pow_succ,← mul_assoc,eval₂_mul,eval_mul,map_mul,eval_X,eval₂_X]
    exact ih.mul hx

/-- Two specializations agreeing on a transcendence basis cannot follow
different branches when both tend to the same embedding. -/
theorem unique_branch {B : Type} {b : B → K} (hb : IsTranscendenceBasis ℚ b)
    (i : K →+* ℂ) (a d : K →+* UltraGerm u ℂ)
    (h : ∀ y, tends (a y) (i y)) (k : ∀ y, tends (d y) (i y))
    (agree : ∀ j, a (b j) = d (b j)) : a = d := by
  let F := IntermediateField.adjoin ℚ (Set.range b)
  have alg : Algebra.IsAlgebraic F K := hb.isAlgebraic_field
  have : CharZero (UltraGerm u ℂ) := ultraGermCharZero _
  have base : a.comp (algebraMap F K) = d.comp (algebraMap F K) := by
    apply RingHom.ext
    rintro ⟨x,hx⟩
    change a x = d x
    induction hx using IntermediateField.adjoin_induction with
    | mem _ h => obtain ⟨j,rfl⟩ := h; exact agree j
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
    | inv x _ hx => rw [map_inv₀,map_inv₀,hx]
  apply RingHom.ext
  intro x
  let P := minpoly F x
  let Q := P.map (algebraMap F K)
  have root : IsRoot Q x := by
    rw [IsRoot.def,← eval₂_eq_eval_map,← aeval_def]
    exact minpoly.aeval F x
  obtain ⟨R,fac⟩ := dvd_iff_isRoot.mpr root
  have simple : R.eval x ≠ 0 := by
    have sep : P.Separable := Algebra.IsSeparable.isSeparable F x
    have nz : Q.derivative.eval x ≠ 0 := by
      rw [derivative_map,← eval₂_eq_eval_map,← aeval_def]
      exact sep.aeval_derivative_ne_zero (minpoly.aeval F x)
    simpa [fac,derivative_mul] using nz
  have nz := (tends_eval a i h (k x) R).nonzero ((map_ne_zero i).mpr simple)
  have zero : Q.eval₂ a (d x) = 0 := by
    rw [eval₂_map,base,← hom_eval₂,← aeval_def,minpoly.aeval,map_zero]
  rw [fac,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C] at zero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right nz)).symm

end Schanuel.Base

#print axioms Schanuel.Base.tends
#print axioms Schanuel.Base.tends.add
#print axioms Schanuel.Base.tends.mul
#print axioms Schanuel.Base.tends.nonzero
#print axioms Schanuel.Base.tends_eval
#print axioms Schanuel.Base.unique_branch

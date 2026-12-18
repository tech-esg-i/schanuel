module
public import OAI.NumberTheory.Transcendence.Geo.An.Henselian
public import OAI.NumberTheory.Transcendence.Geo.An.HolOs
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rank
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Filter Topology Module
open scoped Polynomial
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000

section
open Polynomial
variable {F K A : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [CommRing A] [Algebra ℂ A] [HolRing A]

/-- Lift a finite extension by one simple root in the analytic local ring. -/
theorem finite_lift [FiniteDimensional F K] (i : K →+* ℂ)
    (f : F →+* A) (h : value.toRingHom.comp f = i.comp (algebraMap F K)) :
    ∃ g : K →+* A, value.toRingHom.comp g = i ∧ g.comp (algebraMap F K) = f := by
  let b := Field.powerBasisOfFiniteOfSeparable F K
  let P := minpoly F b.gen
  have root : P.eval₂ (i.comp (algebraMap F K)) (i b.gen) = 0 := by
    rw [← hom_eval₂,← aeval_def,minpoly.aeval,map_zero]
  have sep : P.Separable := Algebra.IsSeparable.isSeparable F b.gen
  have map : (P.map f).map value.toRingHom = P.map (i.comp (algebraMap F K)) := by
    rw [Polynomial.map_map,h]
  obtain ⟨a,ha,va⟩ := lift_root (P.map f) (i b.gen)
    (by rw [map,← eval₂_eq_eval_map]; exact root)
    (by rw [map,derivative_map,← eval₂_eq_eval_map]
        exact sep.eval₂_derivative_ne_zero _ root)
  let : Algebra F A := f.toAlgebra
  have ha' : aeval a (minpoly F b.gen) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map]
    exact ha
  refine ⟨(b.lift a ha').toRingHom,?_,RingHom.ext fun x => (b.lift a ha').commutes x⟩
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := b.exists_eq_aeval' x
  change value.toRingHom (b.lift a ha' (aeval b.gen p)) = _
  rw [b.lift_aeval,
    aeval_def,aeval_def,hom_eval₂,hom_eval₂]
  change p.eval₂ (value.toRingHom.comp f) (value a) = _
  rw [h,va]
end

open IntermediateField
open scoped nonZeroDivisors
variable {B K : Type} [Field K] [CharZero K] {b : B → K}

theorem rational_lift (i : K →+* ℂ) (hb : AlgebraicIndependent ℚ b) :
    ∃ f : adjoin ℚ (Set.range b) →+* HolOs (i ∘ b),
      value.toRingHom.comp f = i.comp (algebraMap (adjoin ℚ (Set.range b)) K) ∧
      ∀ j, f ⟨b j,subset_adjoin _ _ (Set.mem_range_self j)⟩ = HolOs.coord (i ∘ b) j := by
  let R := MvPolynomial B ℚ
  let F := adjoin ℚ (Set.range b)
  let H := HolOs (i ∘ b)
  let : Algebra ℚ (FractionRing R) := OreLocalization.instAlgebra
  let e := hb.aevalEquivField
  let f₀ : R →+* H := MvPolynomial.eval₂Hom ((algebraMap ℂ H).comp (algebraMap ℚ ℂ)) (HolOs.coord (i ∘ b))
  let u : F →+* ℂ := i.comp (algebraMap F K)
  have agree : value.toRingHom.comp f₀ = (u.comp e.toRingHom).comp
      (algebraMap R (FractionRing R)) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [R,f₀,u,e,MvPolynomial.eval₂Hom_C]
    · intro j
      simp [R,f₀,u,e,MvPolynomial.eval₂Hom_X',Function.comp_apply]
      exact HolOs.value_coord (c:=i ∘ b) j
  have good (p : R⁰) : IsUnit (f₀ p) := by
    rw [HolRing.isUnit_iff]
    change (value.toRingHom.comp f₀) p ≠ 0
    rw [agree,RingHom.comp_apply,map_ne_zero_iff _ (RingHom.injective _)]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr
      (nonZeroDivisors.ne_zero p.property)
  let v : FractionRing R →+* H := IsLocalization.lift good
  have compat : value.toRingHom.comp v = u.comp e.toRingHom := by
    apply IsLocalization.ringHom_ext R⁰
    rw [← agree]
    exact RingHom.ext fun p => congrArg value (IsLocalization.lift_eq good p)
  refine ⟨v.comp e.symm.toRingHom,?_,?_⟩
  · exact RingHom.ext fun a => (DFunLike.congr_fun compat (e.symm a)).trans
      (congrArg u (e.apply_symm_apply a))
  intro j
  have gen : (⟨b j,subset_adjoin _ _ (Set.mem_range_self j)⟩ : F) =
      e (algebraMap R (FractionRing R) (MvPolynomial.X j)) := by
    apply Subtype.ext
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]
  rw [gen,RingHom.comp_apply]
  change v (e.symm (e _)) = _
  rw [e.symm_apply_apply,IsLocalization.lift_eq]
  exact MvPolynomial.eval₂Hom_X' _ _ _


/-- Independent coordinates extend to analytic representatives of every
element of the finitely generated field on the full base. -/
theorem analytic_lift (i : K →+* ℂ) (hb : IsTranscendenceBasis ℚ b)
    (s : Set K) [Finite s] (gen : adjoin ℚ s = ⊤) :
    ∃ g : K →+* HolOs (i ∘ b), (∀ a, value (g a) = i a) ∧
      ∀ j, g (b j) = HolOs.coord (i ∘ b) j := by
  let F := adjoin ℚ (Set.range b)
  have alg : Algebra.IsAlgebraic F K := hb.isAlgebraic_field
  have all : adjoin F s = ⊤ := by
    have e := restrictScalars_adjoin_eq_sup ℚ F s
    rw [gen,sup_top_eq] at e
    exact top_unique fun x _ => (show x ∈ (adjoin F s).restrictScalars ℚ by rw [e]; trivial)
  have fd := finiteDimensional_adjoin (K:=F) (S:=s)
    (fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
  rw [all] at fd
  have : FiniteDimensional F K := Module.Finite.of_surjective
    (topEquiv : (⊤ : IntermediateField F K) ≃ₐ[F] K).toLinearMap topEquiv.surjective
  obtain ⟨f,eval,coords⟩ := rational_lift i hb.1
  obtain ⟨g,gv,gf⟩ := finite_lift i f eval
  exact ⟨g,DFunLike.congr_fun gv,fun j => (DFunLike.congr_fun gf
    ⟨b j,subset_adjoin _ _ (Set.mem_range_self j)⟩).trans (coords j)⟩

end Schanuel.Base

#print axioms Schanuel.Base.finite_lift
#print axioms Schanuel.Base.rational_lift
#print axioms Schanuel.Base.analytic_lift

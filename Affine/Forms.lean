module

public import Affine.Core
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 700000

/- Schanuel.ClosedForms -/
/-! The algebraic calculation in the projected-residue lemma. We use
    commutators of actual field derivations, an equivalent way of evaluating
    the exterior derivative of a one-form on a pair of derivations. -/


namespace Schanuel
namespace ClosedForms

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

abbrev FD (k F : Type*) [Field k] [Field F] [Algebra k F] := Derivation k F F

/-- Vanishing exterior derivative, evaluated on two derivations. -/
def IsClosed (f : FD k F → F) : Prop :=
  ∀ D E, D (f E) - E (f D) = f ⁅D, E⁆

/-- Exact differentials are closed. -/
theorem exact_closed (x : F) : IsClosed (k := k) (fun D : FD k F => D x) := by
  intro D E
  exact (Derivation.commutator_apply x).symm

/-- Logarithmic differentials are closed. This is an identity in a field,
    using the product and inverse rules for genuine derivations. -/
theorem logarithmic_closed (y : F) :
    IsClosed (k := k) (fun D : FD k F => y⁻¹ * D y) := by
  intro D E
  simp only [Derivation.leibniz, Derivation.leibniz_inv,
    Derivation.commutator_apply, smul_eq_mul]
  ring

theorem closed_sub {f g : FD k F → F} (hf : IsClosed f) (hg : IsClosed g) :
    IsClosed (fun D => f D - g D) := by
  intro D E
  simp only [map_sub]
  linear_combination (hf D E) - (hg D E)

/-- The actual discrepancy evaluated on derivations is a closed form. -/
theorem discrepancy_closed (z y : F) :
    IsClosed (k := k) (fun D : FD k F => D z - y⁻¹ * D y) :=
  closed_sub (exact_closed z) (logarithmic_closed y)

theorem closed_constant_mul {f : FD k F → F} (hf : IsClosed f) (c : k) :
    IsClosed (fun D => algebraMap k F c * f D) := by
  intro D E
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_algebraMap,
    mul_zero, add_zero, ← mul_sub, hf D E]

/-- Finite sums of closed forms remain closed. -/
theorem closed_sum {ι : Type*} [Fintype ι] (f : ι → FD k F → F)
    (hf : ∀ i, IsClosed (f i)) : IsClosed (fun D => ∑ i, f i D) := by
  classical
  intro D E
  simp only [map_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => hf i D E)

/-- Constant-coefficient projections of a closed vector of forms remain closed. -/
theorem closed_projection {ι : Type*} [Fintype ι] (f : ι → FD k F → F)
    (hf : ∀ i, IsClosed (f i)) (a : ι → k) :
    IsClosed (fun D => ∑ i, algebraMap k F (a i) * f i D) :=
  closed_sum _ (fun i => closed_constant_mul (hf i) (a i))

/-- A derivation kills a simple algebraic root, directly by differentiating
    its polynomial equation. Supplying a separable polynomial is the
    remaining connection to algebraicity in the function-field argument. -/
theorem derivation_kills_simple_root (D : FD k F) (p : Polynomial k) (x : F)
    (hp : Polynomial.aeval x p = 0)
    (hs : Polynomial.aeval x p.derivative ≠ 0) : D x = 0 := by
  have h := D.map_aeval p x
  rw [hp, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hs

/-- The finite coefficient criterion for independence, in pointwise form.
    This is an exact finite linear-independence criterion, not a postulated
    existence of residue or geometric data. -/
def IndependentForms {ι : Type*} [Fintype ι] (β : ι → FD k F → F) : Prop :=
  ∀ c : ι → F, (∀ E, ∑ i, c i * β i E = 0) → ∀ i, c i = 0

/-- Core of Lemma 2.1: dependency coefficients are constants along a
    derivation that annihilates the independent closed forms. -/
theorem coefficients_constant {ι : Type*} [Fintype ι]
    (β : ι → FD k F → F) (f : FD k F → F) (a : ι → F)
    (hβ : ∀ i, IsClosed (β i)) (hf : IsClosed f)
    (hind : IndependentForms β)
    (hrel : ∀ E, f E = ∑ i, a i * β i E)
    (D : FD k F) (hD : ∀ i, β i D = 0) : ∀ i, D (a i) = 0 := by
  classical
  apply hind (fun i => D (a i))
  intro E
  have hfD : f D = 0 := by simp [hrel D, hD]
  have heq : D (f E) = f ⁅D, E⁆ := by
    simpa [hfD] using hf D E
  have hbeq : ∀ i, D (β i E) = β i ⁅D, E⁆ := by
    intro i
    simpa [hD i] using hβ i D E
  rw [hrel E, hrel ⁅D, E⁆] at heq
  simp only [map_sum, Derivation.leibniz, smul_eq_mul] at heq
  simp_rw [hbeq] at heq
  rw [Finset.sum_add_distrib] at heq
  have hs : (∑ i, β i E * D (a i)) = 0 := by
    exact add_left_cancel (heq.trans (add_zero _).symm)
  simpa only [mul_comm] using hs

end ClosedForms
end Schanuel

#print axioms Schanuel.ClosedForms.exact_closed
#print axioms Schanuel.ClosedForms.logarithmic_closed
#print axioms Schanuel.ClosedForms.closed_sub
#print axioms Schanuel.ClosedForms.discrepancy_closed
#print axioms Schanuel.ClosedForms.closed_constant_mul
#print axioms Schanuel.ClosedForms.closed_sum
#print axioms Schanuel.ClosedForms.closed_projection
#print axioms Schanuel.ClosedForms.derivation_kills_simple_root
#print axioms Schanuel.ClosedForms.coefficients_constant

/- Schanuel.ProjectedResidues -/
/-! Algebraic parts of Lemma 2.1, Lemma 2.2 and Section 8.
    The residue map and its geometric realization are explicit inputs to
    these local lemmas. They are NOT assumed to exist for an arbitrary
    function field. Existence and specialization are separate obligations. -/


namespace Schanuel
namespace ProjectedResidues

/-- The coefficient of degree -1 in a differentiated Laurent expansion.
    This is the elementary local computation behind zero exact residue;
    identifying it with a function-field residue map is still open. -/
def derivativeCoefficient {K : Type*} [Field K] (f : ℤ → K) (n : ℤ) : K :=
  ((n+1 : ℤ) : K) * f (n+1)

theorem exact_laurent_residue_zero {K : Type*} [Field K] (f : ℤ → K) :
    derivativeCoefficient f (-1) = 0 := by
  norm_num [derivativeCoefficient]

section Residue
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- Applying a residue functional to a relation between an exact differential
    and logarithmic differentials gives the relation between their orders. -/
theorem residue_of_relation (res : V →ₗ[K] K) (exactForm : V)
    (logForm : ι → V) (a : ι → K) (m : ι → ℤ)
    (hexact : res exactForm = 0) (hlog : ∀ i, res (logForm i) = (m i : K))
    (hrel : exactForm = ∑ i, a i • logForm i) :
    ∑ i, a i * (m i : K) = 0 := by
  classical
  have h := congrArg (fun v => res v) hrel
  simpa only [hexact, map_sum, map_smul, hlog, smul_eq_mul] using h.symm

/-- A moving endpoint has a nonzero order at a chosen zero/pole; when
    the coefficients have no integer relation, that is impossible. -/
theorem independent_residue_obstruction (res : V →ₗ[K] K) (exactForm : V)
    (logForm : ι → V) (a : ι → K) (m : ι → ℤ) (j : ι)
    (hexact : res exactForm = 0) (hlog : ∀ i, res (logForm i) = (m i : K))
    (hrel : exactForm = ∑ i, a i • logForm i)
    (hind : ∀ v : ι → ℤ, (∑ i, a i * (v i : K)) = 0 → ∀ i, v i = 0)
    (hm : m j ≠ 0) : False := by
  exact hm (hind m (residue_of_relation res exactForm logForm a m hexact hlog hrel) j)

end Residue

section Image
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- The projected-residue lifting step: no adjoint action is necessary. -/
theorem lift_residue (A : Submodule K V) (P : V →ₗ[K] W)
    (hker : LinearMap.ker P ≤ A) (m : V) (hm : P m ∈ A.map P) : m ∈ A := by
  rcases hm with ⟨a, ha, heq⟩
  have hsub : m - a ∈ LinearMap.ker P := by
    change P (m - a) = 0
    rw [map_sub, heq, sub_self]
  have hs := A.add_mem (hker hsub) ha
  simpa using hs

/-- A surjective projected image, together with its entire kernel, fills
    the ambient space. This is the linear-algebra part of Lemma 2.2. -/
theorem top_of_projected_top (A : Submodule K V) (P : V →ₗ[K] W)
    (hker : LinearMap.ker P ≤ A) (hmap : A.map P = ⊤) : A = ⊤ := by
  apply top_unique
  intro m _
  apply lift_residue A P hker m
  simp [hmap]

/-- If the projection has kernel the line through m and maps A onto the
    target, a proper A cannot contain m. -/
theorem excluded_direction (A : Submodule K V) (P : V →ₗ[K] W) (m : V)
    (hproper : A ≠ ⊤) (hker : LinearMap.ker P = Submodule.span K {m})
    (hmap : A.map P = ⊤) : m ∉ A := by
  intro hm
  apply hproper (top_of_projected_top A P _ hmap)
  rw [hker, Submodule.span_le]
  simpa using hm

/-- The last algebraic contradiction, once an actual geometric residue
    has been extracted and transferred to the original point. -/
theorem projected_contradiction (A : Submodule K V) (P : V →ₗ[K] W)
    (hker : LinearMap.ker P ≤ A) (m : V) (hm : P m ∈ A.map P)
    (hforbidden : m ∉ A) : False :=
  hforbidden (lift_residue A P hker m hm)

/-- Separate a nonmember of a subspace by an actual linear functional.
    Pass to the quotient, choose a basis, and take a nonzero coordinate. -/
theorem separate_nonmember (A : Submodule K V) (x : V) (hx : x ∉ A) :
    ∃ f : V →ₗ[K] K, (∀ a ∈ A, f a = 0) ∧ f x ≠ 0 := by
  classical
  let q := A.mkQ x
  have hq : q ≠ 0 := by
    intro h
    have hk : x ∈ LinearMap.ker A.mkQ := h
    rw [Submodule.ker_mkQ] at hk
    exact hx hk
  let b := Module.Free.chooseBasis K (V ⧸ A)
  have hb : b.repr q ≠ 0 := by
    intro h
    apply hq
    exact b.repr.injective (by simpa only [map_zero] using h)
  have he : ∃ i, b.repr q i ≠ 0 := by
    by_contra! h
    apply hb
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := he
  let f : V →ₗ[K] K := (Finsupp.lapply i).comp (b.repr.toLinearMap.comp A.mkQ)
  refine ⟨f, ?_, ?_⟩
  · intro a ha
    have hk : a ∈ LinearMap.ker A.mkQ := by
      rw [Submodule.ker_mkQ]
      exact ha
    have h0 : A.mkQ a = 0 := hk
    change b.repr (A.mkQ a) i = 0
    simp [h0]
  · change b.repr q i ≠ 0
    exact hi

/-- Annihilator characterization of the projected differential image. -/
theorem mem_of_annihilators (A : Submodule K V) (x : V)
    (hall : ∀ f : V →ₗ[K] K, (∀ a ∈ A, f a = 0) → f x = 0) : x ∈ A := by
  by_contra hn
  obtain ⟨f, hf, hfx⟩ := separate_nonmember A x hn
  exact hfx (hall f hf)

end Image
end ProjectedResidues
end Schanuel

#print axioms Schanuel.ProjectedResidues.exact_laurent_residue_zero
#print axioms Schanuel.ProjectedResidues.residue_of_relation
#print axioms Schanuel.ProjectedResidues.independent_residue_obstruction
#print axioms Schanuel.ProjectedResidues.lift_residue
#print axioms Schanuel.ProjectedResidues.top_of_projected_top
#print axioms Schanuel.ProjectedResidues.excluded_direction
#print axioms Schanuel.ProjectedResidues.projected_contradiction

#print axioms Schanuel.ProjectedResidues.separate_nonmember
#print axioms Schanuel.ProjectedResidues.mem_of_annihilators

/- Schanuel.ResidueImage -/
/-! The two algebraic bridges in Lemma 2.1: the moving endpoint is
    transcendental over the dependency coefficients, and independent
    linear forms realize arbitrary values simultaneously. The existence
    of a curve and its relative residue map is not asserted here. -/

namespace Schanuel
namespace ResidueImage

section Linear
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [DecidableEq I]

/-- Simultaneous evaluation of a finite list of linear forms. -/
def evalMap (f : I → V →ₗ[K] K) : V →ₗ[K] (I → K) where
  toFun v := fun i => f i v
  map_add' := by intro a b; funext i; simp
  map_smul' := by intro c v; funext i; simp

/-- Duality in the precise pointwise form used in the residue lemma. The
    ambient domain need not be finite-dimensional. -/
theorem independent_eval_surjective (f : I → V →ₗ[K] K)
    (hind : ∀ c : I → K, (∀ v : V, ∑ i, c i * f i v = 0) → ∀ i, c i = 0) :
    Function.Surjective (evalMap f) := by
  classical
  intro x
  by_contra hx
  let A := LinearMap.range (evalMap f)
  have hn : x ∉ A := by
    intro h
    apply hx
    exact h
  obtain ⟨l,hl,hnz⟩ := ProjectedResidues.separate_nonmember A x hn
  let e : I → (I → K) := fun i => Pi.single i (1 : K)
  let c : I → K := fun i => l (e i)
  have hreconstruct (y : I → K) : l y = ∑ i, c i * y i := by
    have hsum : (∑ i : I, y i • e i) = y := by
      funext j
      simp [e, Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    calc
      l y = l (∑ i : I, y i • e i) := by rw [hsum]
      _ = ∑ i, c i * y i := by simp only [map_sum,map_smul,smul_eq_mul,c,mul_comm]
  have hc := hind c (by
    intro v
    have he := hl (evalMap f v) (show evalMap f v ∈ A from ⟨v,rfl⟩)
    rw [hreconstruct] at he
    exact he)
  apply hnz
  rw [hreconstruct]
  simp [hc]

/-- Prescribe values of independent components; all dependent components
    automatically take the values prescribed by the same relations. -/
theorem realize_dependent_values (f : I → V →ₗ[K] K) (g : J → V →ₗ[K] K)
    (a : J → I → K)
    (hind : ∀ c : I → K, (∀ v : V, ∑ i, c i * f i v = 0) → ∀ i, c i = 0)
    (hrel : ∀ j v, g j v = ∑ i, a j i * f i v)
    (x : I → K) (y : J → K) (hy : ∀ j, y j = ∑ i, a j i * x i) :
    ∃ v : V, (∀ i, f i v = x i) ∧ ∀ j, g j v = y j := by
  obtain ⟨v,hv⟩ := independent_eval_surjective f hind x
  have hf : ∀ i, f i v = x i := fun i => congrFun hv i
  refine ⟨v,hf,?_⟩
  intro j
  rw [hrel j v,hy j]
  exact Finset.sum_congr rfl (fun i _ => by rw [hf i])

end Linear

section Derivations
variable {k F I J : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype I] [DecidableEq I]

/-- Exact forms as genuine F-linear functionals on field derivations. -/
def exactEval (x : F) : ClosedForms.FD k F →ₗ[F] F where
  toFun D := D x
  map_add' := by intro D E; rfl
  map_smul' := by intro a D; rfl

/-- Logarithmic discrepancy as a genuine linear functional. -/
def discrepancyEval (z y : F) : ClosedForms.FD k F →ₗ[F] F :=
  exactEval z - y⁻¹ • exactEval y

theorem discrepancyEval_apply (z y : F) (D : ClosedForms.FD k F) :
    discrepancyEval z y D = D z - y⁻¹ * D y := rfl

omit [DecidableEq I] in
/-- The relative coefficient-field step: if a derivation annihilates the
    independent forms but moves an endpoint, that endpoint is not algebraic
    over the algebra generated by the coefficients of all relations. -/
theorem moving_endpoint_transcendental [CharZero F]
    (β : I → ClosedForms.FD k F → F) (γ : J → ClosedForms.FD k F → F)
    (a : J → I → F)
    (hβ : ∀ i, ClosedForms.IsClosed (β i))
    (hγ : ∀ j, ClosedForms.IsClosed (γ j))
    (hind : ClosedForms.IndependentForms β)
    (hrel : ∀ j E, γ j E = ∑ i, a j i * β i E)
    (D : ClosedForms.FD k F) (hD : ∀ i, β i D = 0) (y : F) (hy : D y ≠ 0) :
    ¬ IsAlgebraic (Algebra.adjoin k (Set.range (fun ij : J × I => a ij.1 ij.2))) y := by
  intro ha
  apply hy
  have hc : ∀ c ∈ Set.range (fun ij : J × I => a ij.1 ij.2), D c = 0 := by
    rintro _ ⟨⟨j,i⟩,rfl⟩
    exact ClosedForms.coefficients_constant β (γ j) (a j) hβ (hγ j) hind
      (hrel j) D hD i
  exact AlgebraicDerivations.kills_algebraic_over_adjoin D _ hc y ha

end Derivations
end ResidueImage
end Schanuel

#print axioms Schanuel.ResidueImage.evalMap
#print axioms Schanuel.ResidueImage.independent_eval_surjective
#print axioms Schanuel.ResidueImage.realize_dependent_values
#print axioms Schanuel.ResidueImage.exactEval
#print axioms Schanuel.ResidueImage.discrepancyEval
#print axioms Schanuel.ResidueImage.discrepancyEval_apply
#print axioms Schanuel.ResidueImage.moving_endpoint_transcendental

/- Schanuel.FunctionFieldReduction -/
/-! The first algebraic step of the curve construction in Lemma 2.1:
    choose a transcendence basis containing the moving endpoint. This is
    separate from the existence of a local place or its Laurent embedding. -/
namespace Schanuel
namespace FunctionFieldReduction
noncomputable section

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero F]

set_option maxHeartbeats 1000000 in
/-- A moved element can be included in a transcendence basis over the
    full field of constants of the derivation. -/
theorem basis_containing_moved (D : Derivation k F F) (y : F) (hy : D y ≠ 0) :
    ∃ s : Set F, y ∈ s ∧ IsTranscendenceBasis (AlgebraicDerivations.constantField D)
      (fun a : s => (a : F)) := by
  classical
  let C := AlgebraicDerivations.constantField D
  have ht : Transcendental C y := by
    intro h
    exact hy (AlgebraicDerivations.kills_algebraic_over_constants D y h)
  have hs : AlgebraicIndepOn C id ({y} : Set F) := by
    change AlgebraicIndependent C (fun a : ({y} : Set F) => (a : F))
    let : Subsingleton (↥({y} : Set F)) := ⟨fun a b => Subtype.ext
      ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
    exact (algebraicIndependent_singleton_iff (R := C) ⟨y, by simp⟩).mpr ht
  obtain ⟨s, hys, hb⟩ := exists_isTranscendenceBasis_superset hs
  exact ⟨s, hys (by simp), hb⟩

/-- In this chosen basis, every element of the original field is algebraic
    over the algebra generated by the basis. No local place is assumed. -/
theorem algebraic_over_moved_basis (D : Derivation k F F) (y : F) (hy : D y ≠ 0) :
    ∃ s : Set F, y ∈ s ∧ AlgebraicIndependent (AlgebraicDerivations.constantField D)
      (fun a : s => (a : F)) ∧
      ∀ x : F, IsAlgebraic (Algebra.adjoin (AlgebraicDerivations.constantField D) s) x := by
  obtain ⟨s, hs, hb⟩ := basis_containing_moved D y hy
  refine ⟨s, hs, hb.1, ?_⟩
  intro x
  have he : Set.range (fun a : s => (a : F)) = s := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
  have h := hb.isAlgebraic.1 x
  rw [he] at h
  exact h

end
end FunctionFieldReduction
end Schanuel

#print axioms Schanuel.FunctionFieldReduction.basis_containing_moved
#print axioms Schanuel.FunctionFieldReduction.algebraic_over_moved_basis

/- Schanuel.UniversalRelations -/
/-! The universal differential relations needed for Lemma 2.1. A relation
    detected on all field-valued derivations is a relation of genuine
    Kähler differentials, and hence holds for any module-valued derivation.
    Select a basis from the original list of forms (not arbitrary linear
    combinations, which need not be closed). -/

namespace Schanuel
namespace UniversalRelations
noncomputable section

universe u
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Evaluation of a universal form as a linear functional of a derivation. -/
def evalForm (w : KaehlerDifferential k F) : Derivation k F F →ₗ[F] F where
  toFun D := D.liftKaehlerDifferential w
  map_add' D E := by
    let e : (KaehlerDifferential k F →ₗ[F] F) ≃ₗ[F] Derivation k F F :=
      KaehlerDifferential.linearMapEquivDerivation k F
    change (e.symm (D+E)) w = (e.symm D) w + (e.symm E) w
    rw [map_add]
    rfl
  map_smul' a D := by
    let e : (KaehlerDifferential k F →ₗ[F] F) ≃ₗ[F] Derivation k F F :=
      KaehlerDifferential.linearMapEquivDerivation k F
    change (e.symm (a • D)) w = a • (e.symm D) w
    rw [map_smul]
    rfl

@[simp] theorem evalForm_apply (w : KaehlerDifferential k F) (D : Derivation k F F) :
    evalForm w D = D.liftKaehlerDifferential w := rfl

/-- Field-valued derivations separate Kähler differential vectors. -/
theorem zero_of_derivations (w : KaehlerDifferential k F)
    (h : ∀ D : Derivation k F F, D.liftKaehlerDifferential w = 0) : w = 0 := by
  by_contra hn
  obtain ⟨l,_,hl⟩ := ProjectedResidues.separate_nonmember
    (⊥ : Submodule F (KaehlerDifferential k F)) w (by simpa using hn)
  let e : (KaehlerDifferential k F →ₗ[F] F) ≃ₗ[F] Derivation k F F :=
    KaehlerDifferential.linearMapEquivDerivation k F
  have he := h (e l)
  change (e.symm (e l)) w = 0 at he
  rw [LinearEquiv.symm_apply_apply] at he
  exact hl he

/-- A finite linear relation of field-valued evaluations is an actual
    universal relation. This is not an assumption of scalar extension. -/
theorem relation_universal {I : Type*} [Fintype I]
    (w : I → KaehlerDifferential k F) (c : I → F)
    (h : ∀ D : Derivation k F F, ∑ i, c i * D.liftKaehlerDifferential (w i) = 0) :
    ∑ i, c i • w i = 0 := by
  apply zero_of_derivations
  intro D
  simpa only [map_sum,map_smul,smul_eq_mul] using h D

/-- In particular the same relation holds for a derivation valued in any
    compatible module, including an extension field of F. -/
theorem relation_module {I : Type*} [Fintype I]
    {M : Type*} [AddCommGroup M] [Module F M] [Module k M] [IsScalarTower k F M]
    (w : I → KaehlerDifferential k F) (c : I → F)
    (h : ∀ D : Derivation k F F, ∑ i, c i * D.liftKaehlerDifferential (w i) = 0)
    (E : Derivation k F M) : ∑ i, c i • E.liftKaehlerDifferential (w i) = 0 := by
  have hh := congrArg (fun v => E.liftKaehlerDifferential v) (relation_universal w c h)
  simpa only [map_sum,map_smul,map_zero] using hh

/-- Independence of universal forms implies the pointwise independence
    criterion already used in the coefficient-constancy proof. -/
theorem independent_evaluations {I : Type*} [Fintype I]
    (w : I → KaehlerDifferential k F) (h : LinearIndependent F w) :
    ClosedForms.IndependentForms (fun i D => evalForm (w i) D) := by
  classical
  intro c hc
  apply Fintype.linearIndependent_iff.mp h c
  apply relation_universal
  exact hc

/-- Conversely the pointwise criterion implies universal independence. -/
theorem universal_independent {I : Type*} [Fintype I]
    (w : I → KaehlerDifferential k F)
    (h : ClosedForms.IndependentForms (fun i D => evalForm (w i) D)) :
    LinearIndependent F w := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply h c
  intro D
  have he := congrArg (fun v => D.liftKaehlerDifferential v) hc
  simpa only [evalForm_apply,map_sum,map_smul,map_zero,smul_eq_mul] using he

/-- Prescribe the values on independent universal forms by an actual
    field-valued derivation. -/
theorem realize {I : Type*} [Fintype I] (w : I → KaehlerDifferential k F)
    (h : LinearIndependent F w) (x : I → F) :
    ∃ D : Derivation k F F, ∀ i, D.liftKaehlerDifferential (w i) = x i := by
  classical
  obtain ⟨D,hD⟩ := ResidueImage.independent_eval_surjective
    (fun i => evalForm (w i)) (independent_evaluations w h) x
  refine ⟨D,?_⟩
  intro i
  exact congrFun hD i

/-- Select a finite independent sublist spanning a given finite family,
    with its coefficients. The chosen forms are literally original forms. -/
theorem finite_sublist {I : Type u} [Fintype I] {V : Type*}
    [AddCommGroup V] [Module F V] (w : I → V) :
    ∃ (J : Type u) (hJ : Fintype J) (e : J → I),
      letI := hJ
      Function.Injective e ∧ LinearIndependent F (w ∘ e) ∧
        ∃ a : I → J → F, ∀ i, w i = ∑ j, a i j • w (e j) := by
  classical
  obtain ⟨J,e,he,hs,hi⟩ := exists_linearIndependent' F w
  let : Finite J := Finite.of_injective e he
  let hJ : Fintype J := Fintype.ofFinite J
  let : Fintype J := hJ
  have hrep : ∀ i : I, ∃ a : J → F, w i = ∑ j, a j • w (e j) := by
    intro i
    have hm : w i ∈ Submodule.span F (Set.range (w ∘ e)) := by
      rw [hs]
      exact Submodule.subset_span ⟨i,rfl⟩
    have hsum : ∃ a : J → F, (∑ j, a j • w (e j)) = w i := by
      exact (Submodule.mem_span_range_iff_exists_fun F).mp hm
    obtain ⟨a,ha⟩ := hsum
    exact ⟨a,ha.symm⟩
  choose a ha using hrep
  exact ⟨J,hJ,e,he,hi,a,ha⟩

/-- Select an independent sublist of closed forms and derive constancy of
    all its dependence coefficients along any annihilating derivation. -/
theorem closed_sublist {I : Type u} [Fintype I]
    (w : I → KaehlerDifferential k F)
    (hc : ∀ i, ClosedForms.IsClosed (fun D => evalForm (w i) D))
    (D : Derivation k F F) (hD : ∀ i, evalForm (w i) D = 0) :
    ∃ (J : Type u) (hJ : Fintype J) (e : J → I),
      letI := hJ
      Function.Injective e ∧ LinearIndependent F (w ∘ e) ∧
        ∃ a : I → J → F, (∀ i, w i = ∑ j, a i j • w (e j)) ∧
          ∀ i j, D (a i j) = 0 := by
  classical
  obtain ⟨J,hJ,e,he,hi,a,ha⟩ := finite_sublist (F := F) w
  let : Fintype J := hJ
  refine ⟨J,hJ,e,he,hi,a,ha,?_⟩
  intro i j
  apply ClosedForms.coefficients_constant (fun j E => evalForm (w (e j)) E)
    (fun E => evalForm (w i) E) (a i) (fun j => hc (e j)) (hc i)
    (independent_evaluations (w ∘ e) hi) ?_ D (fun j => hD (e j)) j
  intro E
  have heq := congrArg (fun v => E.liftKaehlerDifferential v) (ha i)
  simpa only [evalForm_apply,map_sum,map_smul,smul_eq_mul] using heq

end
end UniversalRelations
end Schanuel

#print axioms Schanuel.UniversalRelations.evalForm
#print axioms Schanuel.UniversalRelations.evalForm_apply
#print axioms Schanuel.UniversalRelations.zero_of_derivations
#print axioms Schanuel.UniversalRelations.relation_universal
#print axioms Schanuel.UniversalRelations.relation_module
#print axioms Schanuel.UniversalRelations.independent_evaluations
#print axioms Schanuel.UniversalRelations.universal_independent
#print axioms Schanuel.UniversalRelations.realize
#print axioms Schanuel.UniversalRelations.finite_sublist
#print axioms Schanuel.UniversalRelations.closed_sublist

/- Schanuel.ResidueDescent -/
/-! Descent of a residue functional to the image of actual field derivations.
    This lemma is independent of the choice of local field or residue map.
    Only linearity over the constants of one annihilating derivation is used.
    The local form identities must be proved in the chosen implementation. -/

namespace Schanuel
namespace ResidueDescent
noncomputable section
variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

set_option maxHeartbeats 1500000 in
/-- The field-valued image contains the prescribed vector if its components
    are computed by an additive local residue functional, linear over the
    constants of an annihilating derivation. The necessary linear relations
    are derived from a sublist of closed forms. -/
theorem realize_residues {I : Type*} [Fintype I]
    (w : I → KaehlerDifferential k F) (v : I → F)
    (D : Derivation k F F) (δ : Derivation k F E) (ρ : E →+ E)
    (hc : ∀ i, ClosedForms.IsClosed (fun D' => UniversalRelations.evalForm (w i) D'))
    (hD : ∀ i, UniversalRelations.evalForm (w i) D = 0)
    (hρ : ∀ a : F, D a = 0 → ∀ x : E, ρ (a • x) = a • ρ x)
    (hv : ∀ i, ρ (δ.liftKaehlerDifferential (w i)) = algebraMap F E (v i)) :
    ∃ D' : Derivation k F F, ∀ i, UniversalRelations.evalForm (w i) D' = v i := by
  classical
  obtain ⟨J,hJ,e,he,hi,a,ha,hca⟩ := UniversalRelations.closed_sublist w hc D hD
  let : Fintype J := hJ
  have hr : ∀ i, v i = ∑ q : J, a i q * v (e q) := by
    intro i
    apply (algebraMap F E).injective
    have hh := congrArg (fun x => ρ (δ.liftKaehlerDifferential x)) (ha i)
    simp only [map_sum,map_smul] at hh
    rw [map_sum]
    calc
      algebraMap F E (v i) = ∑ q : J, ρ (a i q • δ.liftKaehlerDifferential (w (e q))) := by
        simpa only [hv] using hh
      _ = ∑ q : J, algebraMap F E (a i q * v (e q)) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [hρ _ (hca i q),hv,Algebra.smul_def,map_mul]
  obtain ⟨D',hD'⟩ := UniversalRelations.realize (w ∘ e) hi (fun q => v (e q))
  refine ⟨D',?_⟩
  intro i
  change D'.liftKaehlerDifferential (w i) = v i
  rw [ha i,hr i]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [show D'.liftKaehlerDifferential (w (e q)) = v (e q) from hD' q]

end
end ResidueDescent
end Schanuel

#print axioms Schanuel.ResidueDescent.realize_residues

/- Schanuel.AmbientTransfer -/
/-! The scalar-extension bridge for Section 2. The actual base-change
    map of universal differentials is used. Its injectivity for field
    extensions of characteristic zero remains a separate obligation. -/
open scoped TensorProduct
namespace Schanuel
namespace AmbientTransfer
noncomputable section
variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- Extend a field-valued derivation when the actual base-change map of
    universal differentials is injective. The extension is constructed
    by tensoring the functional and choosing a linear left inverse. -/
theorem extend_of_baseChange_injective
    (h : Function.Injective (KaehlerDifferential.mapBaseChange k F E))
    (D : Derivation k F F) :
    ∃ D' : Derivation k E E, ∀ x : F,
      D' (algebraMap F E x) = algebraMap F E (D x) := by
  classical
  let f := KaehlerDifferential.mapBaseChange k F E
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr h
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective hf
  let g : KaehlerDifferential k F →ₗ[F] E :=
    (Algebra.linearMap F E).comp D.liftKaehlerDifferential
  let gE : E ⊗[F] KaehlerDifferential k F →ₗ[E] E :=
    (TensorProduct.isBaseChange F (KaehlerDifferential k F) E).lift g
  let l := gE.comp r
  refine ⟨l.compDer (KaehlerDifferential.D k E),?_⟩
  intro x
  let v : E ⊗[F] KaehlerDifferential k F := 1 ⊗ₜ[F] (KaehlerDifferential.D k F x)
  have hv : f v = KaehlerDifferential.D k E (algebraMap F E x) := by
    change KaehlerDifferential.mapBaseChange k F E
      (1 ⊗ₜ[F] (KaehlerDifferential.D k F x)) = _
    rw [KaehlerDifferential.mapBaseChange_tmul,one_smul,KaehlerDifferential.map_D]
  have hrv : r (f v) = v := LinearMap.congr_fun hr v
  change gE (r (KaehlerDifferential.D k E (algebraMap F E x))) = _
  rw [← hv,hrv]
  change gE (1 ⊗ₜ[F] (KaehlerDifferential.D k F x)) = _
  have he := IsBaseChange.lift_eq (TensorProduct.isBaseChange F (KaehlerDifferential k F) E)
    g (KaehlerDifferential.D k F x)
  change gE (1 ⊗ₜ[F] (KaehlerDifferential.D k F x)) = g (KaehlerDifferential.D k F x) at he
  rw [he]
  simp only [g,LinearMap.comp_apply,Derivation.liftKaehlerDifferential_comp_D,Algebra.linearMap_apply]

end
end AmbientTransfer
end Schanuel

#print axioms Schanuel.AmbientTransfer.extend_of_baseChange_injective

/- Schanuel.RelativeForms -/
/-! The common discrepancy forms for both residue implementations. -/

namespace Schanuel
namespace RelativeLaurent
noncomputable section

section Forms
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Actual relative discrepancy differentials, before taking any local
    Laurent expansion. -/
def forms {n : ℕ} (t : F) (z y : Fin n → F) : Fin (n+1) → KaehlerDifferential k F :=
  Fin.cons (KaehlerDifferential.D k F t)
    (fun i => KaehlerDifferential.D k F (z i) - (y i)⁻¹ • KaehlerDifferential.D k F (y i))

def projectedForms {n : ℕ} {I : Type*} (P : I → Fin (n+1) → k)
    (t : F) (z y : Fin n → F) : I → KaehlerDifferential k F :=
  fun i => ∑ j, (algebraMap k F (P i j)) • forms (k := k) t z y j

def intVector {n : ℕ} (m : Fin n → ℤ) : Fin (n+1) → F :=
  Fin.cons 0 (fun i => (m i : F))

def projectedOrders {n : ℕ} {I : Type*} (P : I → Fin (n+1) → k)
    (m : Fin n → ℤ) : I → F :=
  fun i => ∑ j, algebraMap k F (P i j) * intVector m j

/-- The projections use only base-field coefficients, so they are closed. -/
theorem forms_closed {n : ℕ} (t : F) (z y : Fin n → F) (j : Fin (n+1)) :
    ClosedForms.IsClosed (fun D => UniversalRelations.evalForm (forms (k := k) t z y j) D) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [forms,Fin.cons_zero,UniversalRelations.evalForm_apply,
      Derivation.liftKaehlerDifferential_comp_D] using (ClosedForms.exact_closed (k := k) t)
  · simpa only [forms,Fin.cons_succ,UniversalRelations.evalForm_apply,map_sub,map_smul,
      Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul] using
      (ClosedForms.discrepancy_closed (k := k) (z i) (y i))

theorem projectedForms_closed {n : ℕ} {I : Type*} (P : I → Fin (n+1) → k)
    (t : F) (z y : Fin n → F) (i : I) :
    ClosedForms.IsClosed (fun D => UniversalRelations.evalForm (projectedForms P t z y i) D) := by
  simpa only [projectedForms,UniversalRelations.evalForm_apply,map_sum,map_smul,smul_eq_mul] using
    (ClosedForms.closed_projection (fun j D => UniversalRelations.evalForm (forms (k := k) t z y j) D)
      (forms_closed (k := k) t z y) (P i))

/-- A moved element is transcendental over the full constant field of the
    annihilating derivation. Thus that field can be used in place of the
    smaller field generated by the dependence coefficients. -/
theorem transcendental_over_constants [CharZero F] (D : Derivation k F F)
    (y : F) (hy : D y ≠ 0) : ¬ IsAlgebraic (AlgebraicDerivations.constantField D) y := by
  intro h
  exact hy (AlgebraicDerivations.kills_algebraic_over_constants D y h)

end Forms

end
end RelativeLaurent
end Schanuel

#print axioms Schanuel.RelativeLaurent.forms
#print axioms Schanuel.RelativeLaurent.projectedForms
#print axioms Schanuel.RelativeLaurent.intVector
#print axioms Schanuel.RelativeLaurent.projectedOrders
#print axioms Schanuel.RelativeLaurent.forms_closed
#print axioms Schanuel.RelativeLaurent.projectedForms_closed
#print axioms Schanuel.RelativeLaurent.transcendental_over_constants

/- Schanuel.ResidueFieldCore -/
/-! Projection and residue descent over abstract fields.  Keep the field
    types abstract so that no Hahn-series scalar diamond occurs while
    elaborating the finite sums. -/

namespace Schanuel
namespace ResidueFieldCore
noncomputable section
variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- The tower identity elaborated at three abstract fields, with the
    instances supplied explicitly at a Laurent-series specialization. -/
theorem tower_apply (c : k) : algebraMap k E c = algebraMap F E (algebraMap k F c) :=
  IsScalarTower.algebraMap_apply k F E c

/-- The base-field coefficients in the projection are constants of D.
    Any additive residue map commuting with these scalars commutes with
    the projected vector of evaluations. -/
theorem project {n : ℕ} {I : Type*} (P : I → Fin (n+1) → k)
    (t : F) (z y : Fin n → F) (δ : Derivation k F E) (ρ : E →+ E)
    (v : Fin (n+1) → F)
    (hρ : ∀ (c : k) (x : E), ρ ((algebraMap k F c) • x) =
        (algebraMap k F c) • ρ x)
    (hv : ∀ j, ρ (δ.liftKaehlerDifferential (RelativeLaurent.forms (k := k) t z y j)) =
        algebraMap F E (v j)) (i : I) :
    ρ (δ.liftKaehlerDifferential (RelativeLaurent.projectedForms P t z y i)) =
      algebraMap F E (∑ j, algebraMap k F (P i j) * v j) := by
  classical
  simp only [RelativeLaurent.projectedForms,map_sum,map_smul,map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hρ,hv,Algebra.smul_def]

/-- Complete residue descent when the local identities have been
    established on the unprojected family. -/
theorem descend {n : ℕ} {I : Type*} [Fintype I]
    (P : I → Fin (n+1) → k) (t : F) (z y : Fin n → F)
    (D : Derivation k F F) (δ : Derivation k F E) (ρ : E →+ E)
    (hD : ∀ i, UniversalRelations.evalForm (RelativeLaurent.projectedForms P t z y i) D = 0)
    (m : Fin n → ℤ)
    (hρ : ∀ a : F, D a = 0 → ∀ x : E, ρ (a • x) = a • ρ x)
    (hv : ∀ j, ρ (δ.liftKaehlerDifferential (RelativeLaurent.forms (k := k) t z y j)) =
        algebraMap F E (RelativeLaurent.intVector m j)) :
    ∃ D' : Derivation k F F, ∀ i,
      UniversalRelations.evalForm (RelativeLaurent.projectedForms P t z y i) D' =
        RelativeLaurent.projectedOrders P m i := by
  apply ResidueDescent.realize_residues _ _ D δ ρ
    (RelativeLaurent.projectedForms_closed P t z y) hD hρ
  intro i
  exact project P t z y δ ρ (RelativeLaurent.intVector m)
    (fun c x => hρ _ (D.map_algebraMap c) x) hv i

end
end ResidueFieldCore
end Schanuel

#print axioms Schanuel.ResidueFieldCore.tower_apply
#print axioms Schanuel.ResidueFieldCore.project
#print axioms Schanuel.ResidueFieldCore.descend

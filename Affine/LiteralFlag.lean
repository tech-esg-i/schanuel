module
public import Affine.PlaneRestriction
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! The quotient flag is defined inside the ambient quotient by the
vanishing ideal. Restriction identifies both this subquotient and its
steps with the corresponding spaces of plane polynomials. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Literal
open Module
set_option maxHeartbeats 1400000

section
variable {A L Q : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup Q] [Module ℂ Q]
    (r : A →ₗ[ℂ] L) (e : Q →ₗ[ℂ] L)

/-- The preimage of the polynomials of degree at most d under restriction. -/
def base : Submodule ℂ A := (LinearMap.range e).comap r

/-- The image of B₁ in A_D / I_D, where I_D is the kernel of restriction. -/
def quotient : Submodule ℂ (A ⧸ LinearMap.ker r) :=
  (base r e).map (LinearMap.ker r).mkQ

/-- Intersect first and then project, including lifts of degree greater than d. -/
def step (F : Submodule ℂ A) : Submodule ℂ (A ⧸ LinearMap.ker r) :=
  (F ⊓ base r e).map (LinearMap.ker r).mkQ

theorem step_le (F : Submodule ℂ A) : step r e F ≤ quotient r e :=
  Submodule.map_mono inf_le_right

theorem base_eq {U : Type} [AddCommGroup U] [Module ℂ U]
    (incl : U →ₗ[ℂ] A) (s : U →ₗ[ℂ] Q) (hs : Function.Surjective s)
    (sq : r.comp incl = e.comp s) :
    base r e = LinearMap.range incl ⊔ LinearMap.ker r := by
  have commute (u : U) : r (incl u) = e (s u) := DFunLike.congr_fun sq u
  ext a
  rw [base, Submodule.mem_comap, LinearMap.mem_range, Submodule.mem_sup]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨u,rfl⟩ := hs f
    refine ⟨incl u, ⟨u,rfl⟩, a - incl u, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, commute, hf, sub_self]
  · rintro ⟨_,⟨u,rfl⟩,b,hb,rfl⟩
    refine ⟨s u, ?_⟩
    rw [map_add, LinearMap.mem_ker.mp hb, add_zero, commute]

/-- The first isomorphism theorem applied to the image of any subspace. -/
theorem projection_dim (F : Submodule ℂ A) :
    finrank ℂ (F.map (LinearMap.ker r).mkQ) = finrank ℂ (F.map r) := by
  let t := (LinearMap.ker r).liftQ r le_rfl
  have ht : Function.Injective t :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot (LinearMap.ker r) r le_rfl le_rfl)
  have eq : t.comp (LinearMap.ker r).mkQ = r :=
    Submodule.liftQ_mkQ (LinearMap.ker r) r le_rfl
  rw [(Submodule.equivMapOfInjective t ht (F.map (LinearMap.ker r).mkQ)).finrank_eq,
    ← Submodule.map_comp, eq]

theorem quotient_dim (hr : Function.Surjective r) (he : Function.Injective e) :
    finrank ℂ (quotient r e) = finrank ℂ Q := by
  rw [quotient, projection_dim r, base, Submodule.map_comap_eq_of_surjective (f:=r) hr,
    LinearMap.finrank_range_of_inj he]

/-- Equality of subspaces after restriction. This also records the
identification when the ambient lift of a given class is nonunique. -/
theorem step_image (F : Submodule ℂ A) (U : Submodule ℂ Q)
    (hu : ∀ f, f ∈ U ↔ ∃ a ∈ F, r a = e f) :
    (F ⊓ base r e).map r = U.map e := by
  ext b
  constructor
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    change r a ∈ LinearMap.range e at hb
    obtain ⟨f,hf⟩ := hb
    exact ⟨f, (hu f).mpr ⟨a,ha,hf.symm⟩, hf⟩
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨a,ha,h⟩ := (hu f).mp hf
    exact ⟨a, ⟨ha, ⟨f,h.symm⟩⟩, h⟩

theorem step_dim (he : Function.Injective e) (F : Submodule ℂ A) (U : Submodule ℂ Q)
    (hu : ∀ f, f ∈ U ↔ ∃ a ∈ F, r a = e f) :
    finrank ℂ (step r e F) = finrank ℂ U := by
  rw [step, projection_dim r, step_image r e F U hu]
  exact (Submodule.equivMapOfInjective e he U).finrank_eq.symm

end

/-- In polynomial coordinates the subspace really is A_d + I_D. -/
theorem plane_base {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d D : ℕ} (B : Matrix I J ℂ) {L : Matrix J I ℂ} (left : L * B = 1) (h : d ≤ D) :
    base (Poly.restrict B D) (Poly.extend J h) =
      LinearMap.range (Poly.extend I h) ⊔ LinearMap.ker (Poly.restrict B D) :=
  base_eq _ _ _ (Poly.restrict B d) (Poly.restrict_surjective B left d) (Poly.square B h)

open OAI.NumberTheory.Transcendence.PolyAction

/-- Restriction identifies A_d / I_d with the degree-d plane polynomials. -/
def plane_equiv {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (B : Matrix I J ℂ) {L : Matrix J I ℂ} (left : L * B = 1) (d : ℕ) :
    (Poly.Space I d ⧸ LinearMap.ker (Poly.restrict B d)) ≃ₗ[ℂ] Poly.Space J d := by
  let r := Poly.restrict B d
  refine LinearEquiv.ofBijective ((LinearMap.ker r).liftQ r le_rfl) ⟨?_,?_⟩
  · exact LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot (LinearMap.ker r) r le_rfl le_rfl)
  · intro f
    obtain ⟨a,ha⟩ := Poly.restrict_surjective B left d f
    exact ⟨(LinearMap.ker r).mkQ a,ha⟩

section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (B : Matrix I J ℂ) {L : Matrix J I ℂ} (left : L * B = 1)
include left
theorem plane_quotient_dim (d : ℕ) :
    finrank ℂ (Poly.Space I d ⧸ LinearMap.ker (Poly.restrict B d)) =
      Fintype.card (Mon J d) :=
  (plane_equiv B left d).finrank_eq.trans (Poly.space_dim J d)

theorem plane_identification {d D : ℕ} (h : d ≤ D) :
    finrank ℂ (quotient (Poly.restrict B D) (Poly.extend J h)) =
      finrank ℂ (Poly.Space I d ⧸ LinearMap.ker (Poly.restrict B d)) :=
  (quotient_dim _ _ (Poly.restrict_surjective B left D) (Poly.extend_injective J h)).trans
    ((Poly.space_dim J d).trans (plane_quotient_dim B left d).symm)

end

end Schanuel.Sheet.Literal

#print axioms Schanuel.Sheet.Literal.base
#print axioms Schanuel.Sheet.Literal.quotient
#print axioms Schanuel.Sheet.Literal.step
#print axioms Schanuel.Sheet.Literal.step_le
#print axioms Schanuel.Sheet.Literal.base_eq
#print axioms Schanuel.Sheet.Literal.projection_dim
#print axioms Schanuel.Sheet.Literal.quotient_dim
#print axioms Schanuel.Sheet.Literal.step_image
#print axioms Schanuel.Sheet.Literal.step_dim
#print axioms Schanuel.Sheet.Literal.plane_base
#print axioms Schanuel.Sheet.Literal.plane_equiv
#print axioms Schanuel.Sheet.Literal.plane_quotient_dim
#print axioms Schanuel.Sheet.Literal.plane_identification

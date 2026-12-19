module
public import Affine.DualFlag
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span

/-! Polynomial restrictions on a plane in displacement coordinates.
The plane matrix need not be square. A left inverse in degree one
suffices for every degree, including degree zero. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Poly
open OAI.NumberTheory.Transcendence
open PolyAction Matrix Module
open Fintype (card)
set_option maxHeartbeats 1400000

abbrev Space (I : Type) (d : ℕ) := Dual ℂ (Mon I d → ℂ)

theorem space_dim (I : Type) [Fintype I] (d : ℕ) :
    finrank ℂ (Space I d) = card (Mon I d) := by
  change finrank ℂ (Module.Dual ℂ (Mon I d → ℂ)) = _
  rw [Subspace.dual_finrank_eq, Module.finrank_pi]

variable {I J : Type} {d D : ℕ}

abbrev extend (I : Type) [Fintype I] [DecidableEq I] (h : d ≤ D) :
    Space I d →ₗ[ℂ] Space I D := (cut I ℂ h).mulVecLin.dualMap

theorem extend_injective (I : Type) [Fintype I] [DecidableEq I] (h : d ≤ D) :
    Function.Injective (extend I h) := by
  apply LinearMap.dualMap_injective_of_surjective
  intro v
  refine ⟨(cut I ℂ h)ᵀ *ᵥ v, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, cut_pad, one_mulVec]

theorem extend_eval [Fintype I] [DecidableEq I] (h : d ≤ D) (f : Space I d) (x : I → ℂ) :
    extend I h f (evalVec D x) = f (evalVec d x) := by
  change f (cut I ℂ h *ᵥ evalVec D x) = _
  apply congrArg f
  funext i
  exact cut_vec h (evalVec D x) i

theorem left_of_pivots [Fintype I] [DecidableEq I] [DecidableEq J]
    {B : Matrix I J ℂ} (col : J → I)
    (hp : ∀ b b', B (col b) b' = if b = b' then 1 else 0) :
    ∃ L : Matrix J I ℂ, L * B = 1 := by
  refine ⟨Matrix.of fun b i => if col b = i then 1 else 0, ?_⟩
  ext b b' : 1
  simp [Matrix.mul_apply, hp, Matrix.one_apply]

variable [Fintype J]

abbrev restrict (B : Matrix I J ℂ) (D : ℕ) :
    Space I D →ₗ[ℂ] Space J D := (affMat D B 0).mulVecLin.dualMap

theorem restrict_eval (B : Matrix I J ℂ) (f : Space I D) (u : J → ℂ) :
    restrict B D f (evalVec D u) = f (evalVec D (B *ᵥ u)) := by
  change f (affMat D B 0 *ᵥ evalVec D u) = _
  rw [affMat_mulVec_evalVec_linear]

/-- The kernel is the actual degree-bounded vanishing ideal of the plane. -/
theorem ideal_iff (B : Matrix I J ℂ) (f : Space I D) :
    f ∈ LinearMap.ker (restrict B D) ↔ ∀ u : J → ℂ, f (evalVec D (B *ᵥ u)) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro eq u
    exact (restrict_eval B f u).symm.trans (DFunLike.congr_fun eq (evalVec D u))
  · intro van
    have le : Submodule.span ℂ (Set.range (fun u : J → ℂ => evalVec D u)) ≤
        LinearMap.ker (restrict B D f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      exact LinearMap.mem_ker.mpr ((restrict_eval B f u).trans (van u))
    rw [span_evalVec] at le
    apply LinearMap.ext
    intro v
    exact LinearMap.mem_ker.mp (le (show v ∈ (⊤ : Submodule ℂ (Mon J D → ℂ)) from
      Submodule.mem_top))

/-- The scalar coordinate of an affine-group element is one plus
its displacement. Removing the locus of zero scalar leaves precisely
the same vanishing ideal, in each degree separately. -/
theorem ideal_on_group [DecidableEq J] (B : Matrix I J ℂ) (f : Space I D)
    (a : I) (b : J) (pivot : ∀ j, B a j = if b = j then 1 else 0) :
    f ∈ LinearMap.ker (restrict B D) ↔
      ∀ u : J → ℂ, 1 + (B *ᵥ u) a ≠ 0 → f (evalVec D (B *ᵥ u)) = 0 := by
  constructor
  · exact fun h u _ => (ideal_iff B f).mp h u
  intro van
  let p : MvPolynomial J ℂ := 1 + MvPolynomial.X b
  have hp : p ≠ 0 := by
    intro h
    have bad := congrArg (MvPolynomial.eval (0 : J → ℂ)) h
    simp [p] at bad
  have le : Submodule.span ℂ (evalVec D '' {u : J → ℂ | MvPolynomial.eval u p ≠ 0}) ≤
      LinearMap.ker (restrict B D f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change MvPolynomial.eval u p ≠ 0 at hu
    have scalar : (B *ᵥ u) a = u b := by simp [mulVec, dotProduct, pivot]
    apply LinearMap.mem_ker.mpr
    rw [restrict_eval]
    apply van
    simpa [scalar, p] using hu
  rw [span_evalVec_open (d := D) p hp (Or.inl inferInstance)] at le
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro v
  exact LinearMap.mem_ker.mp (le (show v ∈ (⊤ : Submodule ℂ (Mon J D → ℂ)) from
    Submodule.mem_top))

theorem restrict_surjective [Fintype I] [DecidableEq J] (B : Matrix I J ℂ)
    {L : Matrix J I ℂ} (left : L * B = 1) (D : ℕ) :
    Function.Surjective (restrict B D) := by
  apply LinearMap.dualMap_surjective_of_injective
  have back : Function.LeftInverse (affMat D L 0).mulVecLin (affMat D B 0).mulVecLin := by
    intro v
    change affMat D L 0 *ᵥ (affMat D B 0 *ᵥ v) = v
    rw [mulVec_mulVec, ← affMat_mul_linear, left, affMat_one, one_mulVec]
  exact back.injective

/-- Extension in degree and restriction to a plane commute on polynomials. -/
theorem square [Fintype I] [DecidableEq I] [DecidableEq J]
    (B : Matrix I J ℂ) (h : d ≤ D) :
    (restrict B D).comp (extend I h) = (extend J h).comp (restrict B d) := by
  apply LinearMap.ext
  intro f
  change f.comp ((cut I ℂ h).mulVecLin.comp (affMat D B 0).mulVecLin) =
    f.comp ((affMat d B 0).mulVecLin.comp (cut J ℂ h).mulVecLin)
  rw [← mulVecLin_mul, ← mulVecLin_mul, cut_aff]

end Schanuel.Sheet.Poly

#print axioms Schanuel.Sheet.Poly.Space
#print axioms Schanuel.Sheet.Poly.space_dim
#print axioms Schanuel.Sheet.Poly.extend
#print axioms Schanuel.Sheet.Poly.extend_injective
#print axioms Schanuel.Sheet.Poly.extend_eval
#print axioms Schanuel.Sheet.Poly.left_of_pivots
#print axioms Schanuel.Sheet.Poly.restrict
#print axioms Schanuel.Sheet.Poly.restrict_eval
#print axioms Schanuel.Sheet.Poly.ideal_iff
#print axioms Schanuel.Sheet.Poly.ideal_on_group
#print axioms Schanuel.Sheet.Poly.restrict_surjective
#print axioms Schanuel.Sheet.Poly.square

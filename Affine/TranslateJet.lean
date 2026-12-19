module
public import Affine.LocalCoordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Schanuel.JetBound
open PolyAction Matrix HolRing Filter Topology Module
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}

/-- Differentiate a column of all monomials in a holomorphic curve. -/
theorem moments (u : ℂ → I → ℂ) (w : I → ℂ)
    (du : ∀ i, HasDerivAt (fun t => u t i) (w i) 0) (m : Mon I D) :
    HasDerivAt (fun t => evalVec D (u t) m) (raiseL w (evalVec D (u 0)) m) 0 := by
  simp only [evalVec_eq,monoEval_prod,raiseL_apply]
  convert HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _ => (du i).fun_pow (m.val i)) using 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase _ _ hi,
    show (lower m i).val i = m.val i - 1 by simp [lower_val], show
      ∏ j ∈ Finset.univ.erase i, u 0 j ^ (lower m i).val j =
      ∏ j ∈ Finset.univ.erase i, u 0 j ^ m.val j by
        exact Finset.prod_congr rfl fun j hj => by
          simp [lower_val,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1],
    smul_eq_mul]
  ring

theorem translation (u : ℂ → I → ℂ) (w : I → ℂ)
    (du : ∀ i, HasDerivAt (fun t => u t i) (w i) 0)
    (v : Mon I D → ℂ) (m : Mon I D) :
    HasDerivAt (fun t => (affMat D 1 (u t) *ᵥ v) m)
      ((affMat D 1 (u 0) *ᵥ raiseL w v) m) 0 := by
  have hv : v ∈ Submodule.span ℂ (Set.range (evalVec D)) := by rw [span_evalVec]; trivial
  induction hv using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x,rfl⟩ := e
    rw [raise_aff,one_mulVec]
    simp only [affMat_mulVec_evalVec,one_mulVec]
    exact moments (fun t => x + u t) w (fun i => (du i).const_add _) m
  | zero => simp [hasDerivAt_const]
  | add x y _ _ hx hy =>
    simp only [map_add,mulVec_add,Pi.add_apply]
    exact hx.add hy
  | smul a v _ ih =>
    simp only [map_smul,mulVec_smul,Pi.smul_apply]
    exact ih.const_smul a

theorem product_rule {H J : Type} [Fintype J] (A : ℂ → Matrix H J ℂ)
    (v : ℂ → J → ℂ) (V : J → ℂ) (dA : (J → ℂ) → H → ℂ)
    (da : ∀ x i, HasDerivAt (fun t => (A t *ᵥ x) i) (dA x i) 0)
    (dv : ∀ j, HasDerivAt (fun t => v t j) (V j) 0) (i : H) :
    HasDerivAt (fun t => (A t *ᵥ v t) i) (dA (v 0) i + (A 0 *ᵥ V) i) 0 := by
  classical
  have entry (j : J) : HasDerivAt (fun t => A t i j) (dA (Pi.single j 1) i) 0 := by
    simpa only [mulVec_single_one,Matrix.col_apply] using da (Pi.single j 1) i
  have eq := (da (v 0) i).unique
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (entry j).mul_const (v 0 j)))
  rw [eq,mulVec,dotProduct,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ => (entry j).mul (dv j))

theorem moving_translation (u : ℂ → I → ℂ) (w : I → ℂ)
    (du : ∀ i, HasDerivAt (fun t => u t i) (-w i) 0)
    (v : ℂ → Mon I D → ℂ) (V : Mon I D → ℂ)
    (dv : ∀ j, HasDerivAt (fun t => v t j) (V j) 0) (m : Mon I D) :
    HasDerivAt (fun t => (affMat D 1 (u t) *ᵥ v t) m)
      ((affMat D 1 (u 0) *ᵥ (V - raiseL w (v 0))) m) 0 := by
  have h := product_rule (fun t => affMat D 1 (u t)) v V _
    (translation u (-w) du) dv m
  simpa only [map_neg,LinearMap.neg_apply,mulVec_neg,Pi.neg_apply,
    sub_eq_neg_add,mulVec_add,Pi.add_apply] using h

end Schanuel.Base

#print axioms Schanuel.Base.moments
#print axioms Schanuel.Base.translation
#print axioms Schanuel.Base.product_rule
#print axioms Schanuel.Base.moving_translation

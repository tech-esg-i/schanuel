/- Supplement to the OpenAI library. Exact total weight via a slack coordinate. See upstream/ORIGIN.md. -/
module
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound
open PolyAction Fintype
variable {J : Type*}

private lemma split_deg (m : Option J →₀ ℕ) :
    m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)

/-- A term of degree e allows d+1-e choices for one more exponent. -/
def slack (J : Type*) (d : ℕ) :
    (Σ i : Mon J d, Fin (d+1-i.val.degree)) ≃ Mon (Option J) d where
  toFun x := ⟨x.1.val.optionElim x.2.val, by
    rw [split_deg, Finsupp.some_optionElim,Finsupp.optionElim_apply_none]
    have := x.2.isLt
    omega⟩
  invFun y := ⟨⟨y.val.some,by have := y.le; rw [split_deg] at this; omega⟩,
    ⟨y.val none,by have := y.le; rw [split_deg] at this; dsimp; omega⟩⟩
  left_inv := by
    rintro ⟨⟨v,hv⟩,⟨j,hj⟩⟩
    simp
    exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv y := Mon.ext (Finsupp.optionElim_some _)

/-- Exact total degree of all monomials, with no division. -/
theorem degree_mass (J : Type*) [Fintype J] (d : ℕ) :
    (card J + 1) * (∑ i : Mon J d, i.val.degree) = card J * d * card (Mon J d) := by
  have eq := Fintype.card_congr (slack J d)
  rw [Fintype.card_sigma] at eq
  simp only [Fintype.card_fin] at eq
  have sum : card (Mon (Option J) d) + (∑ i : Mon J d, i.val.degree) =
      card (Mon J d) * (d+1) := by
    rw [← eq,← Finset.sum_add_distrib]
    have h (i : Mon J d) := Nat.sub_add_cancel (i.le.trans (Nat.le_succ _))
    simp [h]
  have step : card (Mon (Option J) d) * (card J + 1) = card (Mon J d) * (d + card J + 1) := by
    rw [Mon.card,Fintype.card_option,Mon.card]
    exact Simplex.step _ _
  have h := congrArg (fun n => n * (card J+1)) sum
  rw [add_mul,step] at h
  nlinarith only [h]

theorem real_mass (J : Type*) [Fintype J] (d : ℕ) :
    (∑ i : Mon J d, (i.val.degree : ℝ)) =
      (1-1/((card J:ℝ)+1))*d*card (Mon J d) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (degree_mass J d)
  push_cast at h
  field_simp
  linarith only [h]

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

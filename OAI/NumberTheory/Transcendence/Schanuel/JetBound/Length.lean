/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement

/-!
# From the degree bound to a length bound

A strict embedding identifies the measurement of a profile with that of the pullback.
Applying this identity to the profiles in a certificate gives a strict length bound per
row.
-/

public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Growth Matrix MovingFlags ArithmeticPlane MomentPacking
open scoped Alphabet

variable [StateSpace.Facts]

section

variable {D : Type} {B : ScaledFamily D}
    {k s : LogScale B.U} {N R : ℕ} {η : ℝ}
    (F : Measurement B k s N R η)

lemma pay_rate :
    Rate η N F.a where
  base := F.a_zero
  shift b d bd := by
    calc
      _ = ∑ _ ∈ Finset.Ico b (b+d), η := by simp [mul_comm]
      _ ≤ ∑ l ∈ Finset.Ico b (b+d), (F.a (l+1) - F.a l) :=
        Finset.sum_le_sum fun l hl => (F.inc _ ((Finset.mem_Ico.mp hl).2.trans_le bd)).1
      _ = _ := Finset.sum_Ico_sub _ (by omega)

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

lemma lt_wire {V : Profile B.U L} {T : Profile B.U Unit}
    (hV : V.Tame k s N) (hT : T.Tame k s N)
    (h : V.degreeSum F.a < Fintype.card L * T.degreeSum F.a) :
    (F.x V).length < Fintype.card L * (F.x T).length := by
  rw [F.length hV, F.length hT, ← map_natCast (algebraMap ℝ (RealGerm B.U)) (Fintype.card L), ← map_mul]
  apply algebraMap_strictMono
  rw [Fintype.card_unit, Nat.cast_one, mul_one]
  linarith only [h]

/-- Read a profile certificate in the measurement. -/
lemma Certificate.length_lt
    {X : Profile B.U I}
    {M : D → Matrix I L ℤ} {e : D → Matrix L Unit ℤ}
    (cert : Certificate k s N η X (matrixGerm B.U M) (matrixGerm B.U e))
    (hX : X.Tame k s N) :
    let y := LimitState.forward (fun i => ComplexDigits.iAct _ (M i)ᵀ) 1 (F.x X)
    y.length < Fintype.card L * (LimitState.forward (fun i => ComplexDigits.iAct _ (e i)ᵀ) 1 y).length := by
  intro y
  obtain ⟨C, V, T, hC, hV, hT, widen, inj, low, cost⟩ := cert
  have q : B.QuasiAdditive (fun i => ComplexDigits.iAct (screen k R i) (M i)ᵀ) :=
    .of_additive fun _ => map_add _
  have qc : y ≤ F.x V := by
    rw [← F.forward hV hC inj]
    exact LimitState.forward_mono q (F.le hX hC widen) _
  have qt : F.x T ≤ LimitState.forward (fun i => ComplexDigits.iAct _ (e i)ᵀ) 1 y := by
    have cap := (F.band hT).upper
    rw [← matrixGerm_mul] at low
    apply LimitState.Map.le_forward _ cap
    refine (LimitState.map_from_forward q).mpr ⟨?_,
      LimitState.map_of_bounds (.of_additive fun _ => map_add _) le_rfl cap⟩
    apply (F.arrow hT hX low).congr
    intro i v
    rw [transpose_mul, ComplexDigits.iAct_mul]
  exact (LimitState.length_mono qc).trans_lt
    ((lt_wire F hV hT (cost F.a (pay_rate F))).trans_le
      (mul_le_mul_of_nonneg_left (LimitState.length_mono qt) (Nat.cast_nonneg _)))

end

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Connection
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.BaseChange
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Profile
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation

/-!
# Profiles adapted to jets

Compare two pullbacks of a profile. One restricts moments to a plane, and the other also
evaluates the moments at zero. A certificate supplies an upper estimate for the first
pullback, a lower estimate for the second, and a strict inequality between their degree
sums per row.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking

variable {ι D : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {d : ℕ}
    {u : Ultrafilter D}

/-- Step behavior and degree bounds for the original profile. The
affine comparison in the last field is written up to overall scalar. -/
structure JetProfile (y z : Option ι → K) (m b : ℕ)
    (X : Profile u (Mon (Option ι) d)) : Prop where
  weight : X.wt = fun j => b + j.val.degree
  dormant : X.dorm = (Flags.logFrame b d (algebraMap K ℂ ∘ z)).map (constGerm u)
  steps : ∃ F : Frame (Mon (Option ι) d) ℂ, X.act = F.map (constGerm u) ∧
    F.Mem 0 (evalVec d 0) ∧
    ∀ l, l ≤ m → ∀ v, F.Mem l v →
      affMat d ((2 * Real.pi * Complex.I) • 1) (fun i => (z i : ℂ)) *ᵥ v ∈
        vecSpan K.val.toRingHom (jet d y z l)

/-- Sufficient rate requirements on the active length function. -/
structure Rate (floor : ℝ) (N : ℕ) (a : ℕ → ℝ) : Prop where
  base : a 0 = 0
  -- Retain the measured increment on the dormant interval as well.
  shift : ∀ b d, b+d ≤ N → floor * d ≤ a (b+d) - a b

lemma Rate.initial {floor : ℝ} {N : ℕ} {a : ℕ → ℝ}
    (h : Rate floor N a) (j : ℕ) (le : j ≤ N) : floor * j ≤ a j := by
  simpa [h.base] using h.shift 0 j (by simpa using le)

def Certificate (k s : LogScale u) (N : ℕ) (floor : ℝ)
    {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (X : Profile u I) (M : Matrix I L (UltraGerm u ℤ)) (e : Matrix L Unit (UltraGerm u ℤ)) : Prop :=
  ∃ (C : Profile u I) (V : Profile u L) (T : Profile u Unit),
    C.Tame k s N ∧ V.Tame k s N ∧ T.Tame k s N ∧
    X.Arrow k s C 1 ∧ V.Inj k s C M ∧ T.Arrow k s X (M * e) ∧
    ∀ a, Rate floor N a → V.degreeSum a < Fintype.card L * T.degreeSum a

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

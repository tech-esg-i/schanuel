module
public import Affine.FiniteBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # A test of a single terminal codimension
The ambient dimension is n+1. The pair of indices is uniform in the plane
dimension q. The proof uses only the elementary simplex estimates.
-/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization
open JetBound.Simplex
set_option maxHeartbeats 1000000

def TerminalSize (n : ℕ) (δ : ℝ) (d m : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ (2:ℝ)^(n+1) ≤ δ * L ∧
    d = 2*(n+1)*(2*L+1)^n ∧ m = 2*L*d

namespace TerminalSize

theorem exists_pair (n : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ d m : ℕ, TerminalSize n δ d m := by
  obtain ⟨L,h⟩ := exists_nat_ge (max 1 ((2:ℝ)^(n+1) / δ))
  obtain ⟨a,b⟩ := max_le_iff.mp h
  let d := 2*(n+1)*(2*L+1)^n
  exact ⟨d,2*L*d,L,by exact_mod_cast (zero_lt_one.trans_le a),
    (div_le_iff₀' pos).mp b,rfl,rfl⟩

/-- The boundary term occupies at most half of the ambient simplex. -/
theorem half {n d m L : ℕ} (hd : d = 2*(n+1)*(2*L+1)^n) (hm : m = 2*L*d) :
    2 * size n (m+d) ≤ size (n+1) d := by
  have stretch : m+d+1 ≤ (2*L+1)*(d+1) := by
    rw [hm, show (2*L+1)*(d+1) = 2*L*d+d+1+2*L by ring]
    exact Nat.le_add_right _ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
  rw [step n d]
  calc
    _ ≤ 2 * ((2*L+1)^n * size n d) * (n+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dilate n (Nat.succ_pos _) stretch))
    _ = size n d * d := by rw [hd]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- One jet estimate implies a lower bound for its single codimension C. -/
theorem fraction {n q d m C : ℕ} (hq : q ≤ n+1)
    (small : 2 * size n (m+d) ≤ size (n+1) d)
    (count : size (n+1) d ≤ C * size (n+1-q) d + size n (m+d)) :
    size q d ≤ 2 * C * (n+1).choose q := by
  have h : size (n+1) d ≤ 2 * C * size (n+1-q) d := by
    rw [Nat.mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_right _ (pos (n+1) d)
  calc
    _ = size (n+1) d * size q d := Nat.mul_comm _ _
    _ ≤ 2 * C * size (n+1-q) d * size q d := Nat.mul_le_mul_right _ h
    _ = 2 * C * (size q d * size (n+1-q) d) := by ring
    _ ≤ 2 * C * (size (n+1) d * (n+1).choose q) :=
      Nat.mul_le_mul_left _ (product_le hq d)
    _ = _ := by ring

/-- No summation over jet orders, no price correction depending on q.
The extra unit in m+1 makes the comparison strict even at equality. -/
theorem excess {n q d m C : ℕ} {δ : ℝ} (test : TerminalSize n δ d m)
    (hp : 0 < δ) (hq : q ≤ n+1)
    (count : size (n+1) d ≤ C * size (n+1-q) d + size n (m+d)) :
    (d:ℝ)*size q d < δ * (m+1:ℝ) * C := by
  obtain ⟨L,_,slope,hd,hm⟩ := test
  have h := fraction hq (half hd hm) count
  have hc : 0 < C := by
    by_contra! he
    rw [show C = 0 by omega,mul_zero,zero_mul] at h
    exact (pos q d).not_ge h
  have c : (0:ℝ) < C := by exact_mod_cast hc
  have choose : ((n+1).choose q : ℝ) ≤ (2:ℝ)^(n+1) := by exact_mod_cast Nat.choose_le_two_pow (n+1) q
  have upper := choose.trans slope
  have lower : (size q d:ℝ) ≤ 2 * (C:ℝ) * (n+1).choose q := by exact_mod_cast h
  have ub := lower.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  simp only [hm, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg (α:=ℝ) d), mul_pos hp c]

end TerminalSize
end OAI.NumberTheory.Transcendence.Schanuel.Specialization

#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.exists_pair
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.half
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.fraction
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.excess

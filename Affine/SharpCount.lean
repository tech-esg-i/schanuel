module

public import Affine.FiniteBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Finite counts for a prescribed exponent

Write A(a) for the dimension of plane polynomials of degree strictly less
than a. The numerical input for a relation of order r is the step estimate
q − W(i) ≤ A(i+1) − A(i+1−r), written additively to avoid truncated
subtraction. The analytic derivation of this estimate is separate. -/
public section
namespace Schanuel.Sheet.Sharp
open OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex

/-- Move the start of a sum back one step and keep its final term. -/
theorem shift (A : ℕ → ℕ) (zero : A 0 = 0) (b r : ℕ) :
    (∑ i ∈ Finset.range b, A (i+1-r)) =
      (∑ i ∈ Finset.range b, A (i-r)) + A (b-r) := by
  induction b with
  | zero => simp [zero]
  | succ b ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]

/-- Summing the differences loses at most r copies of the final dimension. -/
theorem telescope (A : ℕ → ℕ) (zero : A 0 = 0) (inc : Monotone A) (b r : ℕ) :
    (∑ i ∈ Finset.range b, A (i+1)) ≤
      (∑ i ∈ Finset.range b, A (i+1-r)) + r*A b := by
  induction r with
  | zero => simp
  | succ r ih =>
    have sub (i : ℕ) : i+1-Nat.succ r = i-r := by omega
    have last := inc (Nat.sub_le b r)
    rw [shift A zero b r] at ih
    simp only [sub, Nat.succ_mul]
    omega

/-- Step i corresponds to order i+1. The conclusion is a lower bound on
the total dimension, in a form valid also when r exceeds the cutoff. -/
theorem total (A : ℕ → ℕ) (zero : A 0 = 0) (inc : Monotone A)
    (q b r : ℕ) (W : ℕ → ℕ)
    (bound : ∀ i < b, q + A (i+1-r) ≤ W i + A (i+1)) :
    b*q ≤ (∑ i ∈ Finset.range b, W i) + r*A b := by
  have lo := Finset.sum_le_sum (s:=Finset.range b) fun i hi =>
    bound i (Finset.mem_range.mp hi)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_id] at lo
  have rem := telescope A zero inc b r
  omega

theorem width_mono (h : ℕ) : Monotone (prefixWidth h) := by
  intro i j hij
  by_cases hi : i = 0
  · simp [prefixWidth,hi]
  have hj : j ≠ 0 := by omega
  simp only [prefixWidth,hi,hj,ite_false]
  exact mono h (by omega)

/-- Dilate once after summing. The loss depends only on the detected
order and the dimension bound. -/
theorem loss {r d h N L m : ℕ} (hr : r ≤ d) (hh : h ≤ N)
    (hl : 1 ≤ L) (room : d*L^N < m) :
    r*prefixWidth h (L*m) < m*size h m := by
  have first : prefixWidth h (L*m) ≤ size h (L*m) := by
    unfold prefixWidth
    split
    · exact Nat.zero_le _
    · exact mono _ (Nat.sub_le ..)
  have scale : L*m+1 ≤ L*(m+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  calc
    _ ≤ d * (L^h * size h m) := Nat.mul_le_mul hr (first.trans (dilate h hl scale))
    _ ≤ (d * L^N) * size h m := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl hh))
    _ < _ := Nat.mul_lt_mul_of_pos_right room (pos h m)

/-- The normalized mean at the auxiliary degree is strictly above C m. -/
theorem exceeds {r d h N L m : ℕ} {C : ℝ} (hr : r ≤ d) (hh : h ≤ N)
    (hl : 1 ≤ L) (slope : C+1 < L) (room : d*L^N < m) (W : ℕ → ℕ)
    (bound : ∀ i < L*m,
      size h m + prefixWidth h (i+1-r) ≤ W i + prefixWidth h (i+1)) :
    C*m < (↑(∑ i ∈ Finset.range (L*m), W i) : ℝ) / size h m := by
  have lo := total (prefixWidth h) (by simp [prefixWidth]) (width_mono h)
    (size h m) (L*m) r W bound
  have rem := loss hr hh hl room
  have strict : (L*m)*size h m < (∑ i ∈ Finset.range (L*m), W i) + m*size h m := by
    omega
  have high : (L:ℝ)*m*size h m <
      (↑(∑ i ∈ Finset.range (L*m), W i) : ℝ) + m*(size h m : ℝ) := by
    exact_mod_cast strict
  have hp : 0 < (size h m : ℝ) := by exact_mod_cast pos h m
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [lt_div_iff₀ hp]
  linarith only [high,mul_lt_mul_of_pos_right slope
    (show (0:ℝ) < (m:ℝ)*size h m by positivity)]

/-- One test is fixed before the varying plane dimension h, order r and
step dimensions W. No packet or geometry is assumed in choosing it. -/
theorem choose_test (C : ℝ) (d N : ℕ) :
    ∃ m b : ℕ, 0 < m ∧ 0 < b ∧ ∀ h r : ℕ, h ≤ N → r ≤ d → ∀ W : ℕ → ℕ,
      (↑(∑ i ∈ Finset.range b, W i) : ℝ) / size h m ≤ C*m →
      ¬ (∀ i < b, size h m + prefixWidth h (i+1-r) ≤ W i + prefixWidth h (i+1)) := by
  obtain ⟨L,high⟩ := exists_nat_gt (max 0 (C+1))
  obtain ⟨a,c⟩ := max_lt_iff.mp high
  have hl : 0 < L := by exact_mod_cast a
  let m := d*L^N+1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m,L*m,hm,Nat.mul_pos hl hm,?_⟩
  intro h r hh hr W budget bound
  exact budget.not_gt (exceeds hr hh hl c (Nat.lt_succ_self _) W bound)

/-- Ordinary step i has dimension size h d − size h i. Multiplying
the total by h+1 gives the exact numerator of the saturated mean. -/
theorem ordinary_total (h d : ℕ) :
    (∑ i ∈ Finset.range (d+1), (size h d - size h i)) * (h+1) = h*d*size h d := by
  have widths : (∑ i ∈ Finset.range (d+1), size h i) = size (h+1) d := by
    simpa [prefixWidth] using sum_width (Nat.succ_pos h) 0 (d+1)
  have e : (∑ i ∈ Finset.range (d+1), (size h d - size h i)) + size (h+1) d =
      (d+1)*size h d := by
    rw [← widths,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ Finset.range (d+1), size h d := by
        refine Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (mono h ?_)
        exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      _ = _ := by simp
  have w := congrArg (fun a : ℕ => a*(h+1)) e
  rw [add_mul, step h d, show (d+1)*size h d*(h+1) =
    h*d*size h d + size h d*(d+h+1) by ring] at w
  exact Nat.add_right_cancel w

theorem ordinary_bound (h d n : ℕ) :
    (↑(∑ i ∈ Finset.range n, (size h d - size h i)) : ℝ) / size h d ≤
      (h:ℝ)*d/(h+1) := by
  have le : (∑ i ∈ Finset.range n, (size h d - size h i)) ≤
      ∑ i ∈ Finset.range (d+1), (size h d - size h i) := by
    rcases le_total n (d+1) with a | a
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono a)
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono a)
      intro i _ hi
      have en : ¬ i < d+1 := fun lt => hi (Finset.mem_range.mpr lt)
      exact Nat.sub_eq_zero_of_le (mono h (by omega))
  have hp : 0 < (size h d : ℝ) := by exact_mod_cast pos h d
  rw [div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right (h+1) le).trans_eq (ordinary_total h d)

/-- This numerical implication preserves a preassigned positive rate. -/
theorem prescribed (h d n : ℕ) {η₀ : ℝ} (hp : 0 < η₀) (hu : η₀ ≤ 1) :
    (↑(∑ i ∈ Finset.range n, (size h d - size h i)) : ℝ) / size h d ≤
      ((3-η₀)/η₀)*d := by
  have first : (h:ℝ)*d/(h+1) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have last : 1 ≤ (3-η₀)/η₀ := (le_div_iff₀ hp).mpr (by linarith)
  exact (ordinary_bound h d n).trans
    (first.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) last))

end Schanuel.Sheet.Sharp

#print axioms Schanuel.Sheet.Sharp.shift
#print axioms Schanuel.Sheet.Sharp.telescope
#print axioms Schanuel.Sheet.Sharp.total
#print axioms Schanuel.Sheet.Sharp.width_mono
#print axioms Schanuel.Sheet.Sharp.loss
#print axioms Schanuel.Sheet.Sharp.exceeds
#print axioms Schanuel.Sheet.Sharp.choose_test
#print axioms Schanuel.Sheet.Sharp.ordinary_total
#print axioms Schanuel.Sheet.Sharp.ordinary_bound
#print axioms Schanuel.Sheet.Sharp.prescribed

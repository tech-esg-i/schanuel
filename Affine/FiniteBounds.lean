module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The finite and scalar comparisons used by the integrated theorem.
There is no field, packet or counterexample hypothesis in this module. -/
public section
namespace Schanuel.FiniteBounds
open OAI.NumberTheory.Transcendence.Schanuel.JetBound

/-- Rates for which an interior choice of reserve exists. -/
theorem reserves {η δ : ℝ} (he : η < 1) :
    (∃ β ∈ Set.Ioo (0:ℝ) 1, 1-η/2 < β ∧ δ = (1-β)/2) ↔ δ ∈ Set.Ioo 0 (η/4) := by
  constructor
  · rintro ⟨β,⟨_,hi⟩,lo,rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨lo,hi⟩
    exact ⟨1-2*δ,⟨by linarith, by linarith⟩, by linarith, by ring⟩

/-- A violation at the endpoint supplies a violating interior rate by division.
The measurement at the endpoint itself is never requested. -/
theorem endpoint {η : ℝ} (he : η < 1) (q d D C : ℕ)
    (bound : ∀ β ∈ Set.Ioo (0:ℝ) 1, 1-η/2 < β →
      (1-β)/2 * C ≤ (1-((1-β)/2)/((q:ℝ)+1)) * d * D) :
    η/4 * C ≤ (1-(η/4)/((q:ℝ)+1)) * d * D := by
  let A : ℝ := C + (d:ℝ)*D/((q:ℝ)+1)
  have form (x : ℝ) : x*C ≤ (1-x/((q:ℝ)+1))*d*D ↔ x*A ≤ (d:ℝ)*D := by
    simp only [A,div_eq_mul_inv]
    constructor <;> intro h <;> linarith only [h]
  rw [form]
  by_contra! fail
  have ha : 0 < A := lt_of_le_of_ne (by unfold A; positivity) (by
    intro h
    rw [← h,mul_zero] at fail
    exact (not_lt_of_ge (by positivity)) fail)
  obtain ⟨δ,lo,hi⟩ := exists_between ((div_lt_iff₀ ha).mpr fail)
  obtain ⟨β,hβ,h,rfl⟩ := (reserves he).mpr
    (show δ ∈ Set.Ioo 0 (η/4) from ⟨lt_of_le_of_lt (by positivity) lo,hi⟩)
  exact (not_lt_of_ge ((form _).mp (bound β hβ h))) ((div_lt_iff₀ ha).mp lo)

/-- A positive integer above the normalized cost is enough. -/
theorem choose_slope (q B : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ (1-δ/((q:ℝ)+1)) * B ≤ δ*L := by
  obtain ⟨L,h⟩ := exists_nat_ge (max 1 ((1-δ/((q:ℝ)+1)) * B / δ))
  obtain ⟨a,b⟩ := max_le_iff.mp h
  exact ⟨L,by exact_mod_cast (zero_lt_one.trans_le a), (div_le_iff₀' pos).mp b⟩

/-- The zero order makes equality of the two slopes sufficient. -/
theorem exceeds {δ : ℝ} {d q D C L B : ℕ} (pos : 0 < δ) (hD : 0 < D)
    (slope : (1-δ/((q:ℝ)+1)) * B ≤ δ*L) (gap : (L*d+1)*D ≤ C*B) :
    ¬ δ*C ≤ (1-δ/((q:ℝ)+1))*d*D := by
  intro h
  have lo : ((L:ℝ)*d+1)*D ≤ (C:ℝ)*B := by exact_mod_cast gap
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) B),
    mul_le_mul_of_nonneg_left lo pos.le,
    mul_le_mul_of_nonneg_right slope (show 0 ≤ (d:ℝ)*D by positivity),
    show 0 < δ*D by positivity]

/-- The general finite test needs no transverse cutoff or subdivision. -/
theorem certificate {δ : ℝ} {n q L C : ℕ} (pos : 0 < δ)
    (hq : q ≤ n) (hL : 0 < L) (slope : (1-δ/((q:ℝ)+1)) * n.choose q ≤ δ*L) :
    let d := Simplex.degree n L
    let m := 2*L*d
    (m+1)*Simplex.size n d ≤ C*Simplex.size (n-q) d + Simplex.size n (m+d) →
      ¬ δ*C ≤ (1-δ/((q:ℝ)+1))*d*Simplex.size q d := by
  intro d m a
  obtain ⟨scale,room⟩ := Simplex.enough n hL
  exact exceeds pos (Simplex.pos ..) slope
    (Simplex.full_count hq (Nat.succ_pos _) scale room a)

/-- The sharper example with nine groups of orders, entirely in integers.
It applies to any function satisfying the individual slice estimates. -/
theorem nine_groups {q : ℕ} (hq : q ≤ 3) (c : ℕ → ℕ)
    (lo : ∀ h, h ≤ 5000 → ∀ j, Simplex.slices q (3-q) h (5000-h) ≤
      c j * Simplex.size (3-q) h + Simplex.size (3-1) (j+h)) :
    (16*(q+1)-1)*5000*Simplex.size q 5000 <
      (∑ j ∈ Finset.range (179999+1), c j) * (q+1) := by
  obtain ⟨cap,hi⟩ := Simplex.example_three hq
  exact hi.trans_le (Nat.mul_le_mul_right _
    (Simplex.grouped (n:=3) (by decide) q 5000 20000 9 c _ cap lo))

end Schanuel.FiniteBounds

#print axioms Schanuel.FiniteBounds.reserves
#print axioms Schanuel.FiniteBounds.endpoint
#print axioms Schanuel.FiniteBounds.choose_slope
#print axioms Schanuel.FiniteBounds.exceeds
#print axioms Schanuel.FiniteBounds.certificate
#print axioms Schanuel.FiniteBounds.nine_groups

#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.pos
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.mono
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.step
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.dilate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.split
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.width_step
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.sum_width
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.interval
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.aggregate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.no_extra
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.next_slice
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.translate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.product_le
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.size_fast
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.grouped
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.example_three

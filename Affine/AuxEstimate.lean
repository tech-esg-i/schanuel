module
public import Affine.FlatMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A smaller auxiliary simplex and a uniform terminal estimate

Apply the existing jet count with transverse cutoff e. A second simplex
of size S_q(d-e) gives a uniform lower bound for the missed dimension.
In particular, a multiplier M with δ M ≥ 4 suffices for the flat price.
The ambient dimension is n+1. -/

@[expose] public noncomputable section
namespace Schanuel.AuxEstimate
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction ArithmeticPlane JetBound JetBound.Simplex
open Fintype (card)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 650000

theorem shell (q x : ℕ) :
    size (q+1) (x+1) = size (q+1) x + size q (x+1) := by
  unfold size
  rw [Nat.add_succ (x+1), Nat.choose_succ_succ,
    Nat.add_comm _ ((x+1+q).choose (q+1)), show x+1+q = x+(q+1) by omega]

/-- The increments of the simplex size are nondecreasing. -/
theorem extra (q x s : ℕ) :
    size q x + size q s ≤ size q (x+s) + 1 := by
  cases q with
  | zero => simp
  | succ q =>
    induction s with
    | zero => simp [size]
    | succ s ih =>
      rw [Nat.add_succ x s, shell q (x+s), shell q s]
      have h := mono q (show s+1 ≤ x+s+1 by omega)
      omega

/-- Every transverse slice has room for its degree-e slice and the
nonconstant part of a simplex of degree d-e. -/
theorem lower {n q d e m C : ℕ} (hq : q ≤ n+1) (he : e ≤ d)
    (small : size n (m+e) < size (n+1) e)
    (count : columns q (n+1-q) d e ≤ C * size (n+1-q) e + size n (m+e)) :
    size q (d-e) ≤ C := by
  by_contra! bad
  have slice (u : Mon (Fin (n+1-q)) e) :
      size q (e-u.val.degree) + C ≤ size q (d-u.val.degree) := by
    have h := extra q (e-u.val.degree) (d-e)
    rw [show e-u.val.degree+(d-e) = d-u.val.degree by have := u.le; omega] at h
    omega
  have total := Finset.sum_le_sum (s := Finset.univ)
    (fun u : Mon (Fin (n+1-q)) e => fun _ => slice u)
  rw [Finset.sum_add_distrib, slice_count, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Nat.mul_comm (card (Mon (Fin (n+1-q)) e)),
    Mon.card, Fintype.card_fin, Nat.add_sub_of_le hq] at total
  have h : size (n+1) e + C * size (n+1-q) e ≤
      C * size (n+1-q) e + size n (m+e) := total.trans count
  omega

/-- Bound the discarded shells by copies of the outer shell. -/
theorem shells (q x e : ℕ) :
    size (q+1) (x+e) ≤ size (q+1) x + e * size q (x+e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.add_succ x e, shell q (x+e), Nat.succ_mul,
      ← Nat.add_assoc (size (q+1) x)]
    -- Bound the first e shells by the new outer shell, then add that shell.
    have h : e * size q (x+e) ≤ e * size q (x+e+1) :=
      Nat.mul_le_mul_left e (mono q (Nat.le_succ (x+e)))
    exact Nat.add_le_add_right (Nat.le_trans ih (Nat.add_le_add_left h _)) _

/-- Taking a fraction 1/(2N) as the auxiliary degree retains strictly
more than half of the rows, uniformly in the plane dimension. -/
theorem fraction {q d e C : ℕ} (he : e ≤ d) (room : 2*e*q ≤ d)
    (bound : size q (d-e) ≤ C) : size q d < 2*C := by
  cases q with
  | zero =>
    rw [Simplex.zero] at bound ⊢
    omega
  | succ q =>
    have loss := shells q (d-e) e
    rw [Nat.sub_add_cancel he] at loss
    have small : 2 * (e * size q d) < size (q+1) d := by
      apply Nat.lt_of_mul_lt_mul_right (a := q+1)
      calc
        _ = size q d * (2*e*(q+1)) := by ring
        _ < size q d * (d+q+1) := Nat.mul_lt_mul_of_pos_left (by omega) (pos q d)
        _ = _ := (step q d).symm
    omega

/-- A dimension-independent multiplier M. The degree depends on n and M. -/
def Schedule (n : ℕ) (δ : ℝ) (d m : ℕ) : Prop :=
  ∃ M e : ℕ, 4 ≤ δ * M ∧ e = (n+1)*(M*(2*(n+1))+1)^n ∧
    d = 2*e*(n+1) ∧ m = M*d

theorem schedule (n : ℕ) {δ : ℝ} (hp : 0 < δ) :
    ∃ d m : ℕ, Schedule n δ d m := by
  obtain ⟨M,h⟩ := exists_nat_ge (4 / δ)
  let e := (n+1)*(M*(2*(n+1))+1)^n
  let d := 2*e*(n+1)
  exact ⟨d,M*d,M,e,(div_le_iff₀' hp).mp h,rfl,rfl,rfl⟩

theorem boundary {n d m M e : ℕ}
    (he : e = (n+1)*(M*(2*(n+1))+1)^n)
    (hd : d = 2*e*(n+1)) (hm : m = M*d) :
    size n (m+e) < size (n+1) e := by
  let T := M*(2*(n+1))+1
  have stretch : m+e+1 ≤ T*(e+1) := by
    rw [show T*(e+1) = m+e+1+M*(2*(n+1)) by unfold T; rw [hm,hd]; ring]
    exact Nat.le_add_right _ _
  apply Nat.lt_of_mul_lt_mul_right (a := n+1)
  calc
    _ ≤ (T^n * size n e) * (n+1) :=
      Nat.mul_le_mul_right _ (dilate n (show 1 ≤ T by unfold T; omega) stretch)
    _ = size n e * e := by unfold T; rw [he]; ring
    _ < size n e * (e+n+1) := Nat.mul_lt_mul_of_pos_left (by omega) (pos n e)
    _ = _ := (step n e).symm

/-- The actual translated and scaled arithmetic plane. -/
theorem gap {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    (P : ApproxData J y z U) {d m e : ℕ} (he : e ≤ d)
    (small : size (card ι) (m+e) < size (card ι+1) e) :
    size (card J) (d-e) ≤ missed P d m := by
  have hq : card J ≤ card (Option ι) := Fintype.card_le_of_injective P.pivot P.pivot_injective
  have h := missed_ge P (m:=m) he
  rw [Fintype.card_option, Nat.add_sub_cancel] at h
  rw [Fintype.card_option] at hq
  exact lower hq he small h

theorem flat_margin {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    (P : ApproxData J y z U) {d m : ℕ} {δ : ℝ} (test : Schedule (card ι) δ d m) :
    2 * (d:ℝ) * card (Mon J d) < δ * m * missed P d m := by
  obtain ⟨M,e,slope,he,hd,hm⟩ := test
  have hq : card J ≤ card (Option ι) := Fintype.card_le_of_injective P.pivot P.pivot_injective
  rw [Fintype.card_option] at hq
  have hd0 : 0 < d := by rw [hd,he]; positivity
  have le : e ≤ d := by rw [hd, Nat.mul_succ]; omega
  have room : 2*e*card J ≤ d := by rw [hd]; exact Nat.mul_le_mul_left _ hq
  have h := fraction le room (gap P le (boundary he hd hm))
  have hreal : (size (card J) d : ℝ) < 2 * (missed P d m : ℝ) := by exact_mod_cast h
  have pay := mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg (α:=ℝ) (missed P d m))
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd0
  rw [Mon.card]
  change 2 * (d:ℝ) * size (card J) d < δ * m * missed P d m
  rw [hm, Nat.cast_mul]
  rw [hm] at hreal pay
  linarith only [mul_lt_mul_of_pos_left hreal hp, mul_le_mul_of_nonneg_left pay hp.le]

end Schanuel.AuxEstimate

#print axioms Schanuel.AuxEstimate.shell
#print axioms Schanuel.AuxEstimate.extra
#print axioms Schanuel.AuxEstimate.lower
#print axioms Schanuel.AuxEstimate.shells
#print axioms Schanuel.AuxEstimate.fraction
#print axioms Schanuel.AuxEstimate.Schedule
#print axioms Schanuel.AuxEstimate.schedule
#print axioms Schanuel.AuxEstimate.boundary
#print axioms Schanuel.AuxEstimate.gap
#print axioms Schanuel.AuxEstimate.flat_margin

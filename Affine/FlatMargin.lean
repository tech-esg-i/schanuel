/-
The flat profiles, their tameness and their moment retraction adapt
OpenAI, openai/math, revision 0a7d702ba75d, Schanuel/JetBound/DegreeSum.lean
(Apache-2.0, see upstream/LICENSE and upstream/ORIGIN.md).
The count, the profile comparison and the construction of the certificate
use the single terminal kernel and the full simplex estimate.
-/
module
public import Affine.TerminalPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Flat comparison at the terminal degree

The exact simplex recurrence leaves the boundary strictly below half of
the ambient simplex. Pascal's identity then gives a strict margin for a
flat upper profile, even when the chosen rate is attained exactly.
The certificate uses the active frame at the terminal jet and the
constant dormant degree b. The half-degree argument is separate.
-/
@[expose] public noncomputable section
namespace Schanuel.FlatMargin

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open Specialization
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 650000

section Counts
open JetBound.Simplex

/-- Each entry of a positive Pascal row is at most half its row sum. -/
theorem entry (n q : ℕ) : (n+1).choose q ≤ 2^n := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp
    | succ k =>
      cases k with
      | zero => decide
      | succ j =>
        rw [Nat.choose_eq_zero_of_lt (by omega : 1 < j+2)]
        exact Nat.zero_le _
  | succ n ih =>
    cases q with
    | zero =>
      rw [Nat.choose_zero_right]
      exact Nat.one_le_pow _ _ (by decide)
    | succ j =>
      rw [Nat.choose_succ_succ, pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih j) (ih j.succ)

/-- Keep the extra n+1 in the exact recurrence for the ambient size. -/
theorem strict_half {n d m L : ℕ} (hd : d = 2*(n+1)*(2*L+1)^n) (hm : m = 2*L*d) :
    2 * size n (m+d) < size (n+1) d := by
  have stretch : m+d+1 ≤ (2*L+1)*(d+1) := by
    rw [hm, show (2*L+1)*(d+1) = 2*L*d+d+1+2*L by ring]
    exact Nat.le_add_right _ _
  apply Nat.lt_of_mul_lt_mul_right (a := n+1)
  rw [step n d]
  calc
    _ ≤ 2 * ((2*L+1)^n * size n d) * (n+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dilate n (Nat.succ_pos _) stretch))
    _ = size n d * d := by rw [hd]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (pos n d)

/-- The strict boundary inequality survives the product comparison. -/
theorem strict_fraction {n q d m C : ℕ} (hq : q ≤ n+1)
    (small : 2 * size n (m+d) < size (n+1) d)
    (count : size (n+1) d ≤ C * size (n+1-q) d + size n (m+d)) :
    size q d < 2 * C * (n+1).choose q := by
  have h : size (n+1) d < 2 * (C * size (n+1-q) d) := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := size (n+1) d)
  calc
    _ = size (n+1) d * size q d := Nat.mul_comm _ _
    _ < 2 * (C * size (n+1-q) d) * size q d :=
      Nat.mul_lt_mul_of_pos_right h (pos q d)
    _ = 2 * C * (size q d * size (n+1-q) d) := by ring
    _ ≤ 2 * C * (size (n+1) d * (n+1).choose q) :=
      Nat.mul_le_mul_left _ (product_le hq d)
    _ = _ := by ring

/-- One order covers the cost 2d per row, using the price at m alone. -/
theorem flat_margin {n q d m C : ℕ} {δ : ℝ} (test : TerminalSize n δ d m)
    (hq : q ≤ n+1)
    (count : size (n+1) d ≤ C * size (n+1-q) d + size n (m+d)) :
    2 * (d:ℝ) * size q d < δ * m * C := by
  obtain ⟨L,_,slope,hd,hm⟩ := test
  have ratio : size q d < 2^(n+1) * C := by
    calc
      _ < 2 * C * (n+1).choose q := strict_fraction hq (strict_half hd hm) count
      _ ≤ 2 * C * 2^n := Nat.mul_le_mul_left _ (entry n q)
      _ = _ := by rw [pow_succ]; ring
  have hreal : (size q d : ℝ) < (2:ℝ)^(n+1) * C := by exact_mod_cast ratio
  have hcost := hreal.trans_le (mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg (α:=ℝ) C))
  have hd0 : 0 < d := by rw [hd]; positivity
  have hp : (0:ℝ) < d := by exact_mod_cast hd0
  simp only [hm, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [mul_lt_mul_of_pos_left hcost (show (0:ℝ) < 2*d by positivity)]

/-- Independent alternative under the original low-degree estimates.
T is the dimension of the low-degree intersection, C the full codimension. -/
theorem half_degree {N q l C T : ℕ} (hq : q ≤ N)
    (loss : size q l ≤ C + T) (small : 2*T ≤ size q l) :
    size q (2*l) ≤ 2^(N+1) * C := by
  have low : size q l ≤ 2*C := by omega
  calc
    _ ≤ 2^q * size q l := dilate q (by decide : 1 ≤ 2) (by omega)
    _ ≤ 2^N * (2*C) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hq) low
    _ = _ := by rw [pow_succ]; ring

/-- The half-degree estimate suffices with a multiplier satisfying δM > 2^(N+2). -/
theorem half_margin {N q l d C T M : ℕ} {δ : ℝ} (hq : q ≤ N)
    (loss : size q l ≤ C + T) (small : 2*T ≤ size q l)
    (hd : d = 2*l) (hd0 : 0 < d) (slope : (2:ℝ)^(N+2) < δ*M) :
    2 * (d:ℝ) * size q d < δ * (↑(M*d) : ℝ) * C := by
  have h : size q d ≤ 2^(N+1) * C := by rw [hd]; exact half_degree hq loss small
  have hc : 0 < C := by
    by_contra! he
    rw [show C = 0 by omega, mul_zero] at h
    exact (pos q d).not_ge h
  have upper : (size q d : ℝ) ≤ (2:ℝ)^(N+1) * C := by exact_mod_cast h
  have pay := mul_lt_mul_of_pos_right slope (show (0:ℝ) < C by exact_mod_cast hc)
  rw [pow_succ (2:ℝ) (N+1)] at pay
  have cost : 2 * (size q d : ℝ) < δ * M * C := by linarith only [upper,pay]
  rw [Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_left cost (show (0:ℝ) < d by exact_mod_cast hd0)]

end Counts

open PolyAction Matrix Groups MovingFlags ArithmeticPlane MomentPacking JetBound
open Fintype (card)

section Prices
variable {I D : Type} [Fintype I] [DecidableEq I] {u : Ultrafilter D}
    {k s : LogScale u} {N b d m : ℕ} {δ : ℝ}

/-- Constant weights and a constant dormant degree. -/
def flat (w e : ℕ) (A : Frame I (UltraGerm u ℂ)) : Profile u I :=
  ⟨fun _ => w, A, ⟨fun _ => e,1⟩⟩

theorem tame_flat {w e : ℕ} {A : Frame I (UltraGerm u ℂ)}
    (hw : w ≤ N) (he : e ≤ N) (ha : ∀ i, A.degree i ≤ N)
    (mat : s.All .mild A.mat) (coor : s.All .mild A.coor) :
    (flat w e A).Tame k s N :=
  ⟨fun _ => hw, ha, fun _ => he, mat, coor,
    LogScale.All.sub_one, LogScale.All.sub_one, ShiftGE.one⟩

/-- Price a flat profile using monotonicity and a single lower bound at m.
The rows above m need only carry prices at least a(m). -/
theorem price {A : Frame I (UltraGerm u ℂ)}
    (bd : b+d ≤ N) (cap : ∀ j, A.degree j ≤ N)
    (excess : 2 * (d:ℝ) * card I <
      δ * m * (↑(Finset.univ.filter (fun j => m < A.degree j)).card : ℝ))
    {a : ℕ → ℝ} (base : a 0 = 0)
    (mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j) (pay : δ * m ≤ a m) :
    (flat (b+d) b A).degreeSum a < card I * (oneRow u b d).degreeSum a := by
  let H := Finset.univ.filter (fun j => m < A.degree j)
  have cut : 2 * (d:ℝ) * card I < ∑ j, a (A.degree j) := by
    refine excess.trans_le ?_
    calc
      _ = ∑ _j ∈ H, δ * m := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_comm _ _
      _ ≤ ∑ j ∈ H, a (A.degree j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact pay.trans (mono _ _ (Finset.mem_filter.mp hj).2.le (cap j))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
        (fun j _ _ => by rw [← base]; exact mono 0 _ (Nat.zero_le _) (cap j))
  have dorm := mul_le_mul_of_nonneg_left
    (mono b _ (Nat.le_add_right _ _) bd) (Nat.cast_nonneg (α:=ℝ) (card I))
  simp [oneRow, flat, Profile.degreeSum, base, Finset.sum_sub_distrib]
  linarith only [cut,dorm]

end Prices

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    (P : ApproxData J y z U) {δ : ℝ} {d m : ℕ}

/-- Specialize the full simplex count to the actual translated and scaled plane. -/
theorem gap (test : TerminalSize (card ι) δ d m) :
    2 * (d:ℝ) * card (Mon J d) < δ * m * missed P d m := by
  have hq : card J ≤ card (Option ι) := Fintype.card_le_of_injective P.pivot P.pivot_injective
  have h := missed_ge P (m:=m) (le_refl d)
  rw [columns, slice_count, Fintype.card_fin, Nat.add_sub_of_le hq,
    Fintype.card_option, Nat.add_sub_cancel] at h
  rw [Fintype.card_option] at hq
  rw [Mon.card]
  exact flat_margin test hq h

/-- Pull the active frame along the moment map. Constant dormant degrees
make the two dormant arrow conditions automatic. -/
theorem pull_flat {D : Type} {u : Ultrafilter D} (t : Focus P u)
    {k s : LogScale u} (h : t.Fits k s) (w e : ℕ)
    {A : Frame (Mon (Option ι) d) P.M}
    {V : Frame (Mon J d) P.M}
    (inj : V.Inj A ((Focus.den P ^ d) • affMat d P.Q 0)) :
    (flat w e (V.map t.see)).Inj k s (flat w e (A.map t.see)) (momentMap d t.p t.W) := by
  refine ⟨Profile.Arrow.strict (t.small_momentMap d h) (via_wt (fun _ _ => le_rfl)) ?_
    (via_deg (fun _ _ => le_rfl)), ?_, ?_⟩
  · rw [t.as_seen]
    exact Flags.arrow_map inj.1 _
  · rw [t.as_seen]
    obtain ⟨R,arr,left⟩ := inj.2
    refine ⟨R.map t.see, ?_, fun _ _ => t.mild h _, Flags.arrow_map arr _⟩
    rw [← Matrix.map_mul,left,Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨left,sub,_⟩ := t.split_momentMap d 0 k
    exact ⟨_,left,sub,via_wt (fun _ _ => le_rfl),via_deg (fun _ _ => le_rfl)⟩

/-- A flat certificate at any pair d,m meeting the scalar bound.
No intermediate-scale hypothesis enters this comparison. -/
theorem certificate
    (sufficient : 2 * (d:ℝ) * card (Mon J d) < δ * m * missed P d m) (hp : 0 < δ)
    {D : Type} {u : Ultrafilter D} (t : Focus P u)
    {k s : LogScale u} {N b : ℕ} {X : Profile u (Mon (Option ι) d)}
    (fit : t.Fits k s) (mn : m+1 ≤ N) (bd : b+d ≤ N)
    (p : JetProfile y z m b X) :
    Certificate k s N δ X (momentMap d t.p t.W) (evalColumn d 0) := by
  obtain ⟨A,V,ha,hv,steps,split,width⟩ := terminal_frame P.lift P.Q _ (Focus.proj_left P)
    (pow_ne_zero d (Focus.den_ne P)) m y z (z none) d
  have upper := fun i => (ha i).trans mn
  have lower := fun i => (hv i).trans mn
  have bn : b ≤ N := (Nat.le_add_right b d).trans bd
  refine ⟨_,_,_,?_,?_,tame_oneRow bd,?_,pull_flat P t fit (b+d) b split,
    t.from_lower fit p,?_⟩
  · exact tame_flat bd bn upper (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  · exact tame_flat bd bn lower (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  · refine ⟨.sub_one, ?_, ?_, ?_⟩
    · apply via_wt
      intro i j
      rw [p.weight]
      exact Nat.add_le_add_left j.le b
    · obtain ⟨F,act,_,good⟩ := p.steps
      have ok : F.Arrow (A.map K.val.toRingHom) 1 := by
        apply arrow_of_mem (A:=A.map K.val.toRingHom) (m:=m) ha
        intro l hl v h
        rw [map_step (steps l hl),native_base,P.adv.tau]
        exact good m le_rfl v (fun i hi => h i (lt_of_le_of_lt hl hi))
      rw [act, Matrix.map_one _ (map_zero _) (map_one _)]
      intro i j inv
      exact JetBound.transport K.val.toRingHom F A ok (t.see.comp P.lift) (t.close fit.high) i j inv
    · intro i j inv
      rw [p.dormant] at inv
      change b + j.val.degree < b at inv
      exact ((Nat.le_add_right b _).not_gt inv).elim
  · intro a rate
    have pay := rate.initial m ((Nat.le_succ m).trans mn)
    have mono (i j : ℕ) (ij : i ≤ j) (hj : j ≤ N) : a i ≤ a j := by
      have e : i + (j-i) = j := Nat.add_sub_of_le ij
      have inc := rate.shift i (j-i) (e.le.trans hj)
      rw [e] at inc
      exact sub_nonneg.mp (le_trans (mul_nonneg hp.le (Nat.cast_nonneg _)) inc)
    refine price (A:=V.map t.see) bd lower ?_ rate.base mono pay
    have h := sufficient
    unfold missed at h
    rw [width] at h
    exact h

end Schanuel.FlatMargin

#print axioms Schanuel.FlatMargin.entry
#print axioms Schanuel.FlatMargin.strict_half
#print axioms Schanuel.FlatMargin.strict_fraction
#print axioms Schanuel.FlatMargin.flat_margin
#print axioms Schanuel.FlatMargin.half_degree
#print axioms Schanuel.FlatMargin.half_margin
#print axioms Schanuel.FlatMargin.flat
#print axioms Schanuel.FlatMargin.tame_flat
#print axioms Schanuel.FlatMargin.price
#print axioms Schanuel.FlatMargin.gap
#print axioms Schanuel.FlatMargin.pull_flat
#print axioms Schanuel.FlatMargin.certificate

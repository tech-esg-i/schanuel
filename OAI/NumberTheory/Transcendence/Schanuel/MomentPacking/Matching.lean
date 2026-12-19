/- Modified from OpenAI, openai/math. The integral section uses direct division. See upstream/ORIGIN.md. -/
module

public import Mathlib.Data.Set.Card
public import OAI.Analysis.QuasiAdditivePi
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
public import OAI.NumberTheory.Transcendence.Schanuel.Register.MatrixAction

/-!
# One-sided inversion of an integral digit action

Lift the unsigned digits, divide each coordinate by c, then apply C,
where M C = c I. The only errors are a single carry on lifting a sum
and the remainders on division. Neither the digit map nor the section
has to be a permutation.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Filter MovingFlags

variable {ι : Type*} {s : Scale ι}

/-- Sub-growth ensures negligible logarithms at the associated scale. -/
lemma sub_log_small (r : LogScale s.U)
    (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (hc : r.Sub (seqGerm s.U c)) :
    s.eval (fun i => Real.log (c i).natAbs) = 0 := by
  rw [s.eval_eq_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw, (r.sub_seqGerm _).mp hc (ε/2) (half_pos hε)] with i hi hci
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (s.nonneg _) (Real.log_natCast_nonneg _))]
  by_cases hz : (c i).natAbs = 0
  · rw [hz, Nat.cast_zero, Real.log_zero, mul_zero]
    exact hε
  have h : Real.log (c i).natAbs ≤ ε/2 * r.height i := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    simpa [Int.norm_eq_abs] using hci
  refine (mul_le_mul_of_nonneg_left h (s.nonneg i)).trans_lt ?_
  rw [mul_left_comm, hi, mul_one]
  exact half_lt_self hε

/-- Euclidean division is a quasi-additive inverse to multiplication
on the integers. The defect of the right inverse has at most |c| values. -/
lemma divide_int (r : LogScale s.U)
    (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (small : r.Sub (seqGerm s.U c)) (nz : ∀ᶠ i in s.U, c i ≠ 0) :
    s.QuasiAdditive (fun i (z : ℤ) => z / c i) ∧
    s.Near (fun i (z : ℤ) => c i * (z / c i)) (fun _ z => z) := by
  have rem : s.Thin (fun i (z : ℤ) => z % c i) := by
    apply Scale.Thin.of_encard_bound (fun i => (c i).natAbs) (sub_log_small r hw c small).le
    filter_upwards [nz] with i hi
    let a (j : Fin (c i).natAbs) : ℤ := j.val
    have sub : Set.range (fun z : ℤ => z % c i) ⊆ a '' Set.univ := by
      rintro _ ⟨z,rfl⟩
      have h := Int.emod_nonneg z hi
      exact ⟨⟨(z % c i).toNat,(Int.toNat_lt h).mpr (Int.emod_lt z hi)⟩,
        Set.mem_univ _,Int.toNat_of_nonneg h⟩
    apply (Set.encard_le_encard sub).trans
    apply (Set.encard_image_le a _).trans
    rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ, Nat.card_fin]
  have near : s.Near (fun (_ : ι) (z : ℤ) => z) (fun i z => c i * (z / c i)) :=
    rem.congr fun i z => eq_sub_of_add_eq (Int.emod_add_mul_ediv z (c i))
  have mul : s.QuasiAdditive (fun i (z : ℤ) => c i * z) :=
    .of_additive fun _ _ _ => mul_add ..
  exact ⟨mul.inv (k := fun i (z : ℤ) => z / c i)
    (.of_eventually (nz.mono fun _ h z => Int.mul_ediv_cancel_left z h)) near.symm,near.symm⟩

/-- The unsigned representatives have only two possible carries at each depth. -/
lemma lift_bits (digits : ι → ℕ) (r : LogScale s.U)
    (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1) :
    s.QuasiAdditive (fun i (x : Bits (digits i)) => (x.val : ℤ)) := by
  apply Scale.Thin.of_encard_bound (fun _ => 2)
    (sub_log_small r hw (fun _ => (2:ℤ)) (r.sub_const (2:ℤ))).le
  refine .of_forall fun i => ?_
  let a (j : Fin 2) : ℤ := if j.val = 0 then 0 else -((2^digits i : ℕ) : ℤ)
  have cap : (a '' Set.univ).encard ≤ ↑(2:ℕ) := by
    apply (Set.encard_image_le a _).trans
    rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ, Nat.card_fin]
  refine (Set.encard_le_encard ?_).trans cap
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change (↑(x+y).val - ((x.val : ℤ) + y.val)) ∈ a '' Set.univ
  rcases Bits.val_carry x y with h | h
  · refine ⟨0,Set.mem_univ _,?_⟩
    change (0:ℤ) = _
    omega
  · refine ⟨1,Set.mem_univ _,?_⟩
    change -((2^digits i : ℕ) : ℤ) = _
    omega

lemma divide_bits (digits : ι → ℕ) (r : LogScale s.U)
    (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (small : r.Sub (seqGerm s.U c)) (nz : ∀ᶠ i in s.U, c i ≠ 0) :
    ∃ g : ∀ i, Bits (digits i) → Bits (digits i), s.QuasiAdditive g ∧
      s.Near (fun i x => c i • g i x) (fun _ x => x) := by
  obtain ⟨q,h⟩ := divide_int r hw c small nz
  have red : s.QuasiAdditive (fun i (z : ℤ) => (z : Bits (digits i))) :=
    .of_additive fun _ => Int.cast_add
  let val (i) (x : Bits (digits i)) : ℤ := x.val
  refine ⟨fun i x => ((val i x / c i : ℤ) : Bits (digits i)),
    red.comp (q.comp (lift_bits digits r hw)),?_⟩
  simpa [val,zsmul_eq_mul] using red.map_near (h.comp_right val)

lemma divide_digits {J : Type} [Finite J] (digits : ι → ℕ) (r : LogScale s.U)
    (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (small : r.Sub (seqGerm s.U c)) (nz : ∀ᶠ i in s.U, c i ≠ 0) :
    ∃ g : ∀ i, ComplexDigits (digits i) J → ComplexDigits (digits i) J,
      s.QuasiAdditive g ∧ s.Near (fun i x => c i • g i x) (fun _ x => x) := by
  obtain ⟨g,q,h⟩ := divide_bits digits r hw c small nz
  let u (i) (x : Line (digits i)) := (g i x.1, g i x.2)
  have fst : s.QuasiAdditive (fun i (x : Line (digits i)) => x.1) :=
    .of_additive fun _ _ _ => rfl
  have snd : s.QuasiAdditive (fun i (x : Line (digits i)) => x.2) :=
    .of_additive fun _ _ _ => rfl
  have qu : s.QuasiAdditive u := (q.comp fst).pair (q.comp snd)
  have hu : s.Near (fun i x => c i • u i x) (fun _ x => x) :=
    (h.comp_right fun i (x : Line (digits i)) => x.1).pair
      (h.comp_right fun i (x : Line (digits i)) => x.2)
  refine ⟨fun i x j => u i (x j),
    Scale.QuasiAdditive.piMap (f := fun (_ : J) i => u i) (fun _ => qu),?_⟩
  apply Scale.Near.pi (Y := fun (_ : J) i => Line (digits i))
  exact fun j => hu.comp_right (fun i (x : ComplexDigits (digits i) J) => x j)

open Matrix

/-- Apply the integer right numerator after componentwise division. -/
lemma section_iAct {J : Type} [Fintype J] [DecidableEq J]
    (digits : ι → ℕ)
    (r : LogScale s.U) (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (M : ι → Matrix J J ℤ) (c : ι → ℤ)
    (inv : ∀ i, ∃ C : Matrix J J ℤ, M i * C = c i • 1)
    (small : r.Sub (seqGerm s.U c)) (nz : ∀ᶠ i in s.U, c i ≠ 0) :
    ∃ g : ∀ i, ComplexDigits (digits i) J → ComplexDigits (digits i) J,
      s.QuasiAdditive g ∧
      s.Near (fun i x => ComplexDigits.iAct (digits i) (M i) (g i x)) (fun _ x => x) := by
  choose C hC using inv
  obtain ⟨g,q,h⟩ := divide_digits (J := J) digits r hw c small nz
  have add : s.QuasiAdditive (fun i => ⇑(ComplexDigits.iAct (digits i) (C i))) :=
    .of_additive fun _ => map_add _
  refine ⟨fun i x => ComplexDigits.iAct (digits i) (C i) (g i x),add.comp q,?_⟩
  refine Scale.Near.trans (.of_forall ?_) h
  intro i x
  rw [← ComplexDigits.iAct_mul,hC]
  funext j
  rw [ComplexDigits.iAct_apply]
  simp [Matrix.smul_apply, Matrix.one_apply]

/-! ## Applying a matrix to each band

Record also that projection and inclusion intertwine the action on a band. -/

variable {J K : Type} [Fintype K] {n m : ℕ}

lemma line_smul (e : Line n →+ Line m) (z : ℤ_[2]) (x : Line n) :
    e (PadicInt.toZModPow n z • x) = PadicInt.toZModPow m z • e x := by
  let u := (PadicInt.toZModPow (max n m) z).val
  have h (t : ℕ) (ht : t ≤ max n m) :
      PadicInt.toZModPow t z = (u : Bits t) := by
    rw [← PadicInt.cast_toZModPow _ _ ht]
    exact ZMod.cast_eq_val _
  rw [h _ (le_max_left ..), h _ (le_max_right ..), Nat.cast_smul_eq_nsmul, map_nsmul,
    Nat.cast_smul_eq_nsmul]

lemma line_pAct (e : Line n →+ Line m) (M : Matrix J K ℤ_[2])
    (x : ComplexDigits n K) (j : J) :
    e (ComplexDigits.pAct n M x j) = ComplexDigits.pAct m M (e ∘ x) j := by
  simp [ComplexDigits.pAct_apply, line_smul]

lemma proj_pAct (a b : ℕ) (h : n = a + b)
    (M : Matrix J K ℤ_[2]) (x : ComplexDigits n K) :
    (ComplexDigits.goodChart a b h _).proj (ComplexDigits.pAct n M x) =
      ComplexDigits.pAct a M ((ComplexDigits.goodChart a b h _).proj x) :=
  funext (line_pAct (Line.goodChart a b h).proj M x)

lemma incl_pAct (a b : ℕ) (h : n = a + b)
    (M : Matrix J K ℤ_[2]) (x : ComplexDigits b K) :
    (ComplexDigits.goodChart a b h _).incl (ComplexDigits.pAct b M x) =
      ComplexDigits.pAct n M ((ComplexDigits.goodChart a b h _).incl x) :=
  funext (line_pAct (Line.goodChart a b h).incl M x)

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

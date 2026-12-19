module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
public import OAI.NumberTheory.Transcendence.Shared.LinearNormalization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import OAI.NumberTheory.Transcendence.Arith.Scl.Cuts
public import OAI.NumberTheory.Transcendence.Shared.GenericPoint
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
/-!
# Bounds on polynomials on polydiscs, in bits

Part of the high-index specialization proof (LW).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

scoped notation "bit(" x ")" => (2:ℝ) ^ (x : ℝ)

lemma bit_mono {a b : ℝ} (h : a ≤ b) : bit(a) ≤ bit(b) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma up {x a b : ℝ} (h : x ≤ bit(a)) (hab : a ≤ b) : x ≤ bit(b) := h.trans (bit_mono hab)

lemma bit_pos (a : ℝ) : 0 < bit(a) := by positivity

lemma bit_add (a b : ℝ) : bit(a + b) = bit(a) * bit(b) := Real.rpow_add (by norm_num) _ _

lemma bit_pow (a : ℝ) (n : ℕ) : bit(a) ^ n = bit(a * n) := (Real.rpow_mul_natCast (by norm_num) _ _).symm

lemma le_bit_iff {a b : ℝ} : bit(a) ≤ bit(b) ↔ a ≤ b :=
  Real.rpow_le_rpow_left_iff (by norm_num)

variable {I : Type*}

lemma bit_sum (s : Finset I) (b : I → ℝ) : bit(∑ i ∈ s, b i) = ∏ i ∈ s, bit(b i) :=
  Real.rpow_sum_of_pos (by norm_num) _ _

section
variable {A : Type*} [NormedField A] {a b : ℝ} {x y : A}

lemma bitmul (h : ‖x‖ ≤ bit(a)) (k : ‖y‖ ≤ bit(b)) : ‖x * y‖ ≤ bit(a+b) := by
  rw [norm_mul, bit_add]
  exact mul_le_mul h k (norm_nonneg _) (bit_pos _).le

lemma bitpow (n : ℕ) (h : ‖x‖ ≤ bit(a)) : ‖x ^ n‖ ≤ bit(a*n) := by
  rw [norm_pow, ← bit_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma bitprod {s : Finset I} {c : I → ℝ} {f : I → A}
    (h : ∀ i ∈ s, ‖f i‖ ≤ bit(c i)) :
    ‖∏ i ∈ s, f i‖ ≤ bit(∑ i ∈ s, c i) := by
  rw [norm_prod, bit_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h

lemma bitprod_const {s : Finset I} {f : I → A} (h : ∀ i ∈ s, ‖f i‖ ≤ bit(a)) :
    ‖∏ i ∈ s, f i‖ ≤ bit(s.card * a) := by
  simpa using bitprod (c := fun _ => a) h

lemma bitadd (h : ‖x‖ ≤ bit(a)) (k : ‖y‖ ≤ bit(a)) : ‖x + y‖ ≤ bit(a+1) := by
  refine ((norm_add_le ..).trans (add_le_add h k)).trans ?_
  rw [bit_add, Real.rpow_one, mul_two]

lemma bitsub (h : ‖x‖ ≤ bit(a)) (k : ‖y‖ ≤ bit(a)) : ‖x - y‖ ≤ bit(a+1) :=
  by rw [sub_eq_add_neg]; exact bitadd h (by simpa using k)

lemma bitsum {s : Finset I} {f : I → A} (size : (s.card : ℝ) ≤ bit(b))
    (h : ∀ i ∈ s, ‖f i‖ ≤ bit(a)) :
    ‖∑ i ∈ s, f i‖ ≤ bit(b+a) := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, bit_add]
  exact mul_le_mul_of_nonneg_right size (bit_pos _).le

end

lemma card_d (n : ℕ) : (n+1 : ℝ) ≤ bit(n) := by
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self

namespace Uni

open Polynomial

variable {p : Polynomial ℂ} {r A : ℝ}

def Bound (p : Polynomial ℂ) (r A : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ bit(r) → ‖p.eval z‖ ≤ bit(A)

lemma Bound.coeff (h : Bound p r A) (i : ℕ) : ‖p.coeff i‖ ≤ bit(A - r*i) := by
  let c : ℂ := (bit(r) : ℝ)
  have nc : ‖c‖ = bit(r) := Complex.norm_of_nonneg (bit_pos _).le
  obtain ⟨z, hz, he⟩ := (p.comp (C c * X)).exists_root_norm_ge_coeff i (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  simp only [LinearMap.id_apply, Algebra.algebraMap_self, RingHom.id_apply, comp_C_mul_X_coeff,
    eval_comp, eval_mul, eval_C, eval_X] at he
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  apply (le_div_iff₀ (bit_pos _)).mpr
  rw [norm_mul, norm_pow, nc, bit_pow] at he
  exact he.trans (h _ (by rw [norm_mul, nc, hz.norm_eq_one, mul_one]))

lemma bound_of_coeff (h : ∀ i ≤ p.natDegree, ‖p.coeff i‖ ≤ bit(A - r*i)) :
    Bound p r (p.natDegree + A) := by
  intro z hz
  rw [eval_eq_sum_range]
  refine bitsum (by simpa using card_d _) (fun i hi => ?_)
  simpa using bitmul (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (bitpow i hz)

lemma Bound.dilate {s} (h : Bound p r A) (hrs : r ≤ s) :
    Bound p s (p.natDegree + (A + (s-r) * p.natDegree)) := by
  refine bound_of_coeff (fun i hi => up (h.coeff i) ?_)
  have : (s-r)*i ≤ (s-r)*p.natDegree :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by linarith)
  linarith

lemma Bound.three {s B t} (h : Bound p r A) (k : Bound p s B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Bound p (t*r + (1-t)*s) (p.natDegree + (t*A + (1-t)*B)) := by
  refine bound_of_coeff fun i _ => ?_
  rcases le_total (A - r*i) (B - s*i) with hle|hle
  · refine up (h.coeff i) ?_
    linear_combination (1-t) * hle
  · refine up (k.coeff i) ?_
    linear_combination t * hle

lemma Bound.diff {s} (h : Bound p r A) (hs : s ≤ r) {z : ℂ} (hz : ‖z‖ ≤ bit(s)) :
    ‖p.eval z - p.eval 0‖ ≤ bit(p.natDegree + (A+(s-r))) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine bitsum (by simpa using card_d _) (fun i hi => ?_)
  rcases i with _|i
  · simpa using (bit_pos (A+(s-r))).le
  rw [zero_pow (by simp), mul_zero, sub_zero]
  refine up (bitmul (h.coeff _) (bitpow _ hz)) ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

private lemma eval_le_mahler (p : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ bit(p.natDegree) * p.mahlerMeasure := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.natDegree.choose i * p.mahlerMeasure := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
        (p.norm_coeff_le_choose_mul_mahlerMeasure i)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma mahler_le_eval (p : Polynomial ℂ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ p.mahlerMeasure ≤ bit(p.natDegree) * ‖p.eval z‖ := by
  obtain ⟨i, -, hi⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => ‖p.coeff i‖) ⟨0, by simp⟩
  obtain ⟨z, hz, he⟩ := p.exists_root_norm_ge_coeff i (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  refine ⟨z, hz.norm_eq_one.le, p.mahlerMeasure_le_sum_norm_coeff.trans ?_⟩
  rw [sum_over_range _ (by simp)]
  refine (Finset.sum_le_sum (fun j hj => (hi j hj).trans he)).trans ?_
  simpa using mul_le_mul_of_nonneg_right (card_d p.natDegree) (norm_nonneg (p.eval z))

lemma sync [Fintype I] (p : I → Polynomial ℂ) (x : I → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (d : ℝ) (hd : ∑ i, ((p i).natDegree : ℝ) ≤ d) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      (∏ i, ‖(p i).eval (x i)‖) ≤ bit(2*d) * (∏ i, ‖(p i).eval z‖) := by
  let q := ∏ i, p i
  obtain ⟨z, hz, he⟩ := mahler_le_eval q
  refine ⟨z, hz, (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => eval_le_mahler _ _ (hx i))).trans ?_⟩
  let m : Polynomial ℂ →* ℝ :=
    ⟨⟨mahlerMeasure, mahlerMeasure_one⟩, mahlerMeasure_mul⟩
  have em : (∏ i, (p i).mahlerMeasure) = q.mahlerMeasure := (map_prod m p _).symm
  rw [Finset.prod_mul_distrib, ← bit_sum, em, ← norm_prod, ← eval_prod, two_mul, bit_add, mul_assoc]
  have hqd : (q.natDegree : ℝ) ≤ d :=
    le_trans (by exact_mod_cast natDegree_prod_le _ p) hd
  exact mul_le_mul (bit_mono hd)
    (he.trans (mul_le_mul_of_nonneg_right (bit_mono hqd) (norm_nonneg _)))
    q.mahlerMeasure_nonneg (bit_pos _).le

end Uni

variable {ι R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

open MvPolynomial

/-- Restriction to the line x + t y, over a specified map. -/
def ray (f : R →+* S) (x y : ι → S) : MvPolynomial ι R →+* Polynomial S :=
  eval₂Hom (Polynomial.C.comp f)
    (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)

lemma ray_C (f : R →+* S) (x y : ι → S) (r : R) :
    ray f x y (C r) = Polynomial.C (f r) := by simp [ray]

lemma ray_X (f : R →+* S) (x y : ι → S) (i : ι) :
    ray f x y (X i) = Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X := by simp [ray]

lemma hom_ray (f : R →+* S) (x y : ι → S) (g : Polynomial S →+* A) (p : MvPolynomial ι R) :
    g (ray f x y p) = eval₂Hom (g.comp (Polynomial.C.comp f))
      (fun i => g (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)) p := by
  refine RingHom.congr_fun (f := g.comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

lemma eval_ray (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) (t : S) :
    (ray f x y p).eval t = eval₂Hom f (fun i => x i + y i * t) p := by
  refine RingHom.congr_fun (f := (Polynomial.evalRingHom t).comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

lemma map_ray (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) (g : S →+* A) :
    (ray f x y p).map g = ray (g.comp f) (g ∘ x) (g ∘ y) p := by
  refine RingHom.congr_fun (f := (Polynomial.mapRingHom g).comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

open Shared.LinearNormalization in
lemma ray_algebraMap [Algebra R S] (x : ι → S) (y : ι → R) (p : MvPolynomial ι R) :
    ray (algebraMap R S) x (algebraMap R S ∘ y) p = line p x y :=
  rfl

lemma degree_map_le (f : R →+* S) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

lemma ray_map (f : R →+* S) (g : S →+* A) (x y : ι → A) (p : MvPolynomial ι R) :
    ray g x y (map f p) = ray (g.comp f) x y p := eval₂Hom_map_hom ..

lemma degree_ray_le (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) :
    (ray f x y p).natDegree ≤ p.totalDegree := by
  rw [← RingHom.id_comp f, ← ray_map]
  exact (Shared.LinearNormalization.natDegree_line_le (map f p) x y).trans (degree_map_le _ _)

/-- Closed polydisc of radius 2^r. -/
def Disc (z : ι → ℂ) (r : ℝ) (x : ι → ℂ) : Prop :=
  ∀ i, ‖x i - z i‖ ≤ bit(r)

def Short (r : ℝ) (x : ι → ℂ) : Prop := ∀ i, ‖x i‖ ≤ bit(r)

def Bound (f : R →+* ℂ) (p : MvPolynomial ι R) (z : ι → ℂ) (r a : ℝ) : Prop :=
  ∀ x, Disc z r x → ‖eval₂Hom f x p‖ ≤ bit(a)

/-- Unit polydisc. -/
abbrev Small (f : R →+* ℂ) (p : MvPolynomial ι R) (a : ℝ) : Prop :=
  Bound f p 0 0 a

variable {f : R →+* ℂ} {p : MvPolynomial ι R} {z x : ι → ℂ} {r s a b : ℝ}

lemma Short.mono (h : Short r x) (hrs : r ≤ s) : Short s x := fun i => up (h i) hrs

lemma Disc.mono (h : Disc z r x) (hrs : r ≤ s) : Disc z s x := fun i => up (h i) hrs

lemma disc_self (z : ι → ℂ) (r) : Disc z r z := fun _ => by
  rw [sub_self, norm_zero]; positivity

lemma disc_zero : Disc 0 r x ↔ Short r x := by simp [Disc, Short]

lemma Disc.short (h : Disc z r x) (hz : Short s z) (hrs : r ≤ s) : Short (s+1) x :=
  fun i => by simpa using bitadd (up (h i) hrs) (hz i)

lemma Bound.mono (h : Bound f p z r a) (hab : a ≤ b) : Bound f p z r b :=
  fun _ hy => up (h _ hy) hab

lemma Bound.sub (h : Bound f p z r a) (hs : s ≤ r) : Bound f p z s a :=
  fun _ hy => h _ (hy.mono hs)

lemma Bound.center (h : Bound f p z r a) : ‖eval₂Hom f z p‖ ≤ bit(a) :=
  h _ (disc_self _ _)

lemma Bound.on_ray (h : Bound f p z r a) {v : ι → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) :
    Uni.Bound (ray f z v p) r a := by
  intro t ht
  rw [eval_ray]
  exact h _ (fun i => by
    simpa [norm_mul] using mul_le_mul (hv i) ht (norm_nonneg _) zero_le_one)

lemma Disc.ray (h : Disc z s x) :
    ∃ (v : ι → ℂ) (t : ℂ), (∀ i, ‖v i‖ ≤ 1) ∧ ‖t‖ ≤ bit(s) ∧
      x = fun i => z i + v i * t := by
  let t : ℂ := (bit(s) : ℝ)
  have nt : ‖t‖ = bit(s) := Complex.norm_of_nonneg (bit_pos _).le
  have t0 : t ≠ 0 := norm_pos_iff.mp (nt.symm ▸ bit_pos _)
  refine ⟨fun i => (x i - z i) / t, t, fun i => ?_, nt.le, ?_⟩
  · rw [norm_div, nt]
    exact (div_le_one (bit_pos _)).mpr (h i)
  · funext
    rw [div_mul_cancel₀ _ t0, add_sub_cancel]

lemma Bound.dilate (h : Bound f p z r a) (hrs : r ≤ s) :
    Bound f p z s (a + (1+s-r)*p.totalDegree) := by
  intro x hx
  obtain ⟨v, t, hv, ht, rfl⟩ := hx.ray
  rw [← eval_ray]
  refine up ((h.on_ray hv).dilate hrs _ ht) ?_
  have hd := (Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)
  have hr : 0 ≤ 1+s-r := by linarith
  linear_combination (1+s-r) * hd

lemma Bound.diff (h : Bound f p z r a) (hs : s ≤ r) (hx : Disc z s x) :
    ‖eval₂Hom f x p - eval₂Hom f z p‖ ≤ bit(a + p.totalDegree + (s-r)) := by
  obtain ⟨v, t, hv, ht, rfl⟩ := hx.ray
  have he := (h.on_ray hv).diff hs ht
  simp only [eval_ray, mul_zero, add_zero] at he
  refine up he ?_
  linarith [(Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)]

lemma Bound.three {t} (h : Bound f p z r a) (k : Bound f p z s b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Bound f p z (t*r + (1-t)*s) (t*a + (1-t)*b + p.totalDegree) := by
  intro x hx
  obtain ⟨v, u, hv, hu, rfl⟩ := hx.ray
  rw [← eval_ray]
  refine up ((h.on_ray hv).three (k.on_ray hv) ht ht' _ hu) ?_
  linarith [(Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)]

lemma Bound.eval_short (h : Small f p a) (hx : Short r x) (hr : 0 ≤ r) :
    ‖eval₂Hom f x p‖ ≤ bit(a + (1+r)*p.totalDegree) := by
  simpa only [sub_zero] using h.dilate hr _ (disc_zero.mpr hx)

lemma Bound.at_short (h : Small f p a) (hz : Short r z) (hr : 0 ≤ r) :
    Bound f p z 0 (a + (2+r)*p.totalDegree) := by
  intro x hx
  rw [show 2+r = 1+(r+1) by ring]
  exact h.eval_short (hx.short hz hr) (by positivity)

lemma Bound.coeff (h : Small f p a) (m : ι →₀ ℕ) :
    ‖f (coeff m p)‖ ≤ bit(a) := by
  obtain ⟨x, hx, he⟩ := (map f p).exists_root_norm_ge_coeff m (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  rw [coeff_map_apply, eval_map] at he
  refine he.trans (h _ (disc_zero.mpr ?_))
  intro i; simpa using (hx i).norm_eq_one.le

lemma card_supp [Finite ι] (p : MvPolynomial ι R) :
    (p.support.card : ℝ) ≤ bit(Nat.card ι * p.totalDegree) := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, mul_comm, ← bit_pow]
  exact ((Nat.cast_le (α := ℝ)).mpr (card_support_le p)).trans (by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (card_d _) _)

lemma bound_of_coeff [Finite ι]
    (h : ∀ m ∈ p.support, ‖f (coeff m p)‖ ≤ bit(a - r*m.degree)) :
    Bound f p 0 r (Nat.card ι * p.totalDegree + a) := by
  intro x hx
  rw [disc_zero] at hx
  conv_lhs => rw [p.as_sum, map_sum]
  refine bitsum (card_supp _) (fun m hm => ?_)
  rw [eval₂Hom_monomial]
  have hm' : ‖m.prod (fun i n => x i ^ n)‖ ≤ bit(r*m.degree) := by
    rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
    exact bitprod (fun i _ => bitpow _ (hx i))
  simpa using bitmul (h _ hm) hm'

lemma small_of_coeff [Finite ι] (h : ∀ m, ‖f (coeff m p)‖ ≤ bit(a)) :
    Small f p (Nat.card ι * p.totalDegree + a) :=
  bound_of_coeff fun m _ => by simpa using h m

section Sync
variable [Fintype I]

lemma sync_coord (p : I → MvPolynomial ι R) (x : I → ι → ℂ)
    (hx : ∀ i, Disc z r (x i)) (c : ι) :
    ∃ y : I → ι → ℂ, (∀ i, Disc z r (y i)) ∧
      (∀ i k, y i c = y k c) ∧ (∀ i j, j ≠ c → y i j = x i j) ∧
      (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
        bit(2 * ∑ i, ((p i).totalDegree : ℝ)) * (∏ i, ‖eval₂Hom f (y i) (p i)‖) := by
  classical
  let u i := Function.update (x i) c (z c)
  let a : ℂ := (bit(r) : ℝ)
  have na : ‖a‖ = bit(r) := Complex.norm_of_nonneg (bit_pos _).le
  have a0 : a ≠ 0 := norm_pos_iff.mp (na.symm ▸ bit_pos _)
  let v j := if j = c then a else (0:ℂ)
  let t i := (x i c - z c) / a
  have ht i : ‖t i‖ ≤ 1 := by
    rw [norm_div, na, div_le_one (bit_pos _)]
    exact hx i c
  have e i : (fun j => u i j + v j * t i) = x i := by
    funext j
    by_cases h : j = c
    · simp [u, v, t, h, mul_div_cancel₀ _ a0]
    · simp [u, v, h]
  obtain ⟨w, hw, he⟩ := Uni.sync (fun i => ray f (u i) v (p i)) t ht _
    (Finset.sum_le_sum (fun i _ => (Nat.cast_le (α := ℝ)).mpr (degree_ray_le ..)))
  simp only [eval_ray, e] at he
  refine ⟨fun i j => u i j + v j * w, ?_, by simp [u], ?_, he⟩
  · intro i j
    by_cases h : j = c
    · simpa [u, v, h, norm_mul, na] using mul_le_mul_of_nonneg_left hw (bit_pos r).le
    · simpa [u, v, h] using hx i j
  · intro i j h
    simp [u, v, h]

lemma factors_eval_aux (p : I → MvPolynomial ι R)
    (h : Bound f (∏ i, p i) z r a)
    (s : Finset ι) (x : I → ι → ℂ) (hx : ∀ i, Disc z r (x i))
    (hs : ∀ i k j, j ∉ s → x i j = x k j) :
    (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
      bit(a + 2 * s.card * ∑ i, ((p i).totalDegree : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
      have : ∃ y, Disc z r y ∧ x = fun _ => y := by
        rcases isEmpty_or_nonempty I with he|⟨⟨i⟩⟩
        · exact ⟨z, disc_self _ _, Subsingleton.elim ..⟩
        · exact ⟨x i, hx i, funext (fun k => funext (fun j => hs k i j (by simp)))⟩
      obtain ⟨y, hy, rfl⟩ := this
      simpa [norm_prod] using h y hy
  | @insert c s hc ih =>
      obtain ⟨y, hy, syn, out, he⟩ := sync_coord (f := f) p x hx c
      have hs' (i k : I) (j) (hj : j ∉ s) : y i j = y k j := by
        by_cases hj' : j = c
        · rw [hj', syn i k]
        · rw [out i j hj', out k j hj', hs i k j (by simp [hj, hj'])]
      refine (he.trans (mul_le_mul_of_nonneg_left (ih y hy hs') (bit_pos _).le)).trans ?_
      rw [← bit_add, Finset.card_insert_of_notMem hc]
      push_cast
      apply bit_mono
      exact le_of_eq (by ring)

lemma factors_eval [Finite ι] (p : I → MvPolynomial ι R)
    (h : Bound f (∏ i, p i) z r a)
    (x : I → ι → ℂ) (hx : ∀ i, Disc z r (x i)) :
    (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
      bit(a + 2 * Nat.card ι * ∑ i, ((p i).totalDegree : ℝ)) := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact factors_eval_aux p h _ x hx (by simp)
end Sync

structure Sharp (f : R →+* ℂ) (p : MvPolynomial ι R) (z : ι → ℂ) (r a : ℝ) : Prop where
  bound : Bound f p z r a
  attain : ∃ x, Disc z r x ∧ bit(a) ≤ ‖eval₂Hom f x p‖

lemma exists_sharp (hf : Function.Injective f) (hp : p ≠ 0) (z : ι → ℂ) (r : ℝ) :
    ∃ a, Sharp f p z r a := by
  let D (i) := Metric.closedBall (z i) bit(r)
  let g (x : ι → ℂ) := eval₂Hom f x p
  have cg : Continuous g := by
    simpa only [eval_map] using! (map f p).continuous_eval
  have comp : IsCompact {x | Disc z r x} := by
    simp only [Disc, ← dist_eq_norm_sub, ← Metric.mem_closedBall]
    exact isCompact_pi_infinite (fun _ => isCompact_closedBall ..)
  obtain ⟨x, hx, mx⟩ := comp.exists_isMaxOn ⟨z, disc_self _ _⟩ cg.norm.continuousOn
  have pos : 0 < ‖g x‖ := by
    by_contra! hn
    apply hp
    apply map_injective f hf
    rw [map_zero]
    apply MvPolynomial.funext_set D
    · exact fun i => infinite_of_mem_nhds (z i) (Metric.closedBall_mem_nhds _ (bit_pos _))
    · intro y hy
      rw [map_zero, eval_map]
      exact norm_le_zero_iff.mp ((mx (show Disc z r y from fun i =>
        by rw [← dist_eq_norm_sub]; exact hy i (Set.mem_univ i))).trans hn)
  have eq := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) pos
  exact ⟨_, fun y hy => (mx hy).trans_eq eq.symm, x, hx, eq.le⟩

lemma Sharp.le (h : Sharp f p z r a) (hb : Bound f p z r b) : a ≤ b := by
  obtain ⟨x, hx, he⟩ := h.attain
  exact le_bit_iff.mp (he.trans (hb x hx))

lemma sum_sharp [Fintype I] [Finite ι] (p : I → MvPolynomial ι R) {c : I → ℝ}
    (h : ∀ i, Sharp f (p i) z r (c i))
    (hb : Bound f (∏ i, p i) z r a) :
    (∑ i, c i) ≤ a + 2 * Nat.card ι * ∑ i, ((p i).totalDegree : ℝ) := by
  choose x hx he using fun i => (h i).attain
  rw [← le_bit_iff, bit_sum]
  exact (Finset.prod_le_prod₀ (fun _ _ => (bit_pos _).le) (fun i _ => he i)).trans
    (factors_eval p hb x hx)

/-! ## Selecting a small integral factor -/

abbrev ic : ℤ →+* ℂ := Int.castRingHom ℂ

lemma degree_prod [IsDomain R] (p : I → MvPolynomial ι R) (hp : ∀ i, p i ≠ 0) (s : Finset I) :
    (∏ i ∈ s, p i).totalDegree = ∑ i ∈ s, (p i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, totalDegree_mul_of_isDomain (hp _)
        (Finset.prod_ne_zero_iff.mpr (fun _ _ => hp _)), ih]

lemma unit_degree [IsDomain R] (u : (MvPolynomial ι R)ˣ) :
    (u : MvPolynomial ι R).totalDegree = 0 := by
  have h := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
  simp at h
  omega

lemma factors (p : MvPolynomial ι ℤ) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : Fin n → MvPolynomial ι ℤ), p = ∏ i, q i ∧
      (∀ i, q i ≠ 0) ∧ (∀ i, 0 < (q i).totalDegree → Prime (q i)) := by
  obtain ⟨s, hs, u, e⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  let l := (u : MvPolynomial ι ℤ) :: s.toList
  have H (i) : l.get i = u ∨ Prime (l.get i) := by
    rcases List.mem_cons.mp (List.get_mem l i) with h|h
    · exact .inl h
    · exact .inr (hs _ (Multiset.mem_toList.mp h))
  refine ⟨_, l.get, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← List.prod_ofFn, List.ofFn_get]
    simpa [l, mul_comm] using e.symm
  · rcases H i with h|h
    · exact h.symm ▸ u.ne_zero
    · exact h.ne_zero
  · rcases H i with h|h
    · rw [h, unit_degree]
      exact fun h => (lt_irrefl _ h).elim
    · exact fun _ => h

lemma Bound.small_int_nonneg {p : MvPolynomial ι ℤ} (h : Small ic p a) (hp : p ≠ 0) : 0 ≤ a := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  have h1 : 1 ≤ |MvPolynomial.coeff m p| := by
    have : 0 < |MvPolynomial.coeff m p| := abs_pos.mpr (mem_support_iff.mp hm)
    omega
  rw [← le_bit_iff, Real.rpow_zero]
  refine le_trans ?_ (h.coeff m)
  simp only [ic, Int.coe_castRingHom, Complex.norm_intCast]
  exact_mod_cast h1

lemma Bound.int_low {p : MvPolynomial ι ℤ} {S : ℝ}
    (h : Bound ic p z (-S) b) (hp : p ≠ 0) (hS : 1 ≤ S) (hz : Short S z) :
    -(5*S*p.totalDegree) ≤ b := by
  have h' : Small ic p (b + (1+(S+1)- -S)*p.totalDegree) := by
    intro x hx
    rw [disc_zero] at hx
    exact h.dilate (s := S+1) (by linarith) x
      (fun i => bitsub ((hx.mono (show 0 ≤ S by linarith)) i) (hz i))
  have hd := h'.small_int_nonneg hp
  nlinarith [Nat.cast_nonneg (α := ℝ) p.totalDegree]

/-- Input to an extraction recurrence step. -/
structure ExtractIn (D P S m : ℝ) (z : ι → ℂ) (p : MvPolynomial ι ℤ) : Prop where
  ne : p ≠ 0
  degree : (p.totalDegree : ℝ) ≤ D*m
  unit : Small ic p (D*m*P)
  ball : Bound ic p z (-S) (-(m*S/D))

structure Fitted (D P S : ℝ) (z : ι → ℂ) (q : MvPolynomial ι ℤ) : Prop where
  prime : Prime q
  pos : 0 < q.totalDegree
  unit : Small ic q (D^10 * q.totalDegree * P)
  ball : Bound ic q z (-S) (-(q.totalDegree * S / D^3))

lemma fit [Finite ι] {D P S m : ℝ} {p : MvPolynomial ι ℤ}
    (hd : 1000 ≤ D) (hn : (Nat.card ι : ℝ) ≤ D)
    (hp : 1 ≤ P) (hs : D^100 * P ≤ S) (hm : 1 ≤ m)
    (hz : Short S z) (h : ExtractIn D P S m z p) :
    ∃ q, Fitted D P S z q := by
  obtain ⟨n, q, rfl, qne, qpr⟩ := factors _ h.ne
  let d (i) := ((q i).totalDegree : ℝ)
  choose u hu using fun i => exists_sharp (f := ic) Int.cast_injective (qne i) 0 0
  choose v hv using fun i => exists_sharp (f := ic) Int.cast_injective (qne i) z (-S)
  have hd' : ∑ i, d i ≤ D*m := by
    simpa only [d, degree_prod q qne, Nat.cast_sum] using h.degree
  let w := S / (P * D^6)
  obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, w * u i + v i < -(d i * S / D^3) := by
    apply Finset.exists_lt_of_sum_lt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
      ← Finset.sum_mul]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (sum_sharp q hu h.unit)
      (show 0 ≤ w by exact (
          let cert20 := (@_root_.instHMul ℝ (@_root_.Real.instMul));
          let cert30 := (@_root_.instHPow ℝ ℕ (@_root_.NPow.toPow ℝ (@_root_.Monoid.toNPow ℝ (@_root_.Real.instMonoid))));
          let cert36 := (@_root_.HPow.hPow ℝ ℕ ℝ cert30 (@D) (nat_lit 6));
          let cert37 := (@_root_.HMul.hMul ℝ ℝ ℝ cert20 (@P) cert36);
          let cert38 := (@_root_.HDiv.hDiv ℝ ℝ ℝ (@_root_.instHDiv ℝ (@_root_.DivInvMonoid.toDiv ℝ
            (@_root_.Real.instDivInvMonoid))) (@S) cert37);
          let cert39 := (@_root_.LE.le ℝ (@_root_.Real.instLE) (0 : ℝ) cert38);
          let cert50 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert37);
          let cert51 := (@_root_.HMul.hMul ℝ ℝ ℝ cert20 (@S) cert50);
          let cert53 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4));
          let cert54 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) cert51 cert53);
          let cert65 := (@Arith.Scl.Pack.Env.mk (nat_lit 4) (nat_lit 5) cert54);
          let cert72 := (@Arith.Scl.Pack.full (nat_lit 4) (nat_lit 5) cert54);
          let cert96 := (@_root_.HPow.hPow ℝ ℕ ℝ cert30 (@D) (nat_lit 100));
          let cert120 := (@Arith.Scl.RealTerm.weaken (@Arith.Scl.RealTerm.zero) (@P) (@Arith.Scl.chainSW
            (@Arith.Scl.RealTerm.zero) (1 : ℝ) (@P) (@Arith.Scl.Rules.one_rule) (@hp)));
          (@_root_.Classical.byContradiction cert39 (@fun (xarg1 : (@_root_.Not cert39)) => (@Arith.Scl.Pack.finish (nat_lit
            4) (nat_lit 5) cert54 (nat_lit 20) (@Arith.Scl.Pack.sum cert65 (nat_lit 9) (nat_lit 11) true false
            (@Arith.Scl.Pack.ofLT cert65 cert51 (@Arith.Scl.RealTerm.zero) (nat_lit 9) (nat_lit 0) (@Arith.Scl.Pack.atomM
            (nat_lit 4) (nat_lit 5) cert54 (nat_lit 1) cert51 cert53 cert72) (@Arith.Scl.Pack.zeroP cert65)
            (@Arith.Scl.Asym.realNLe (0 : ℝ) cert38 (@xarg1))) (@Arith.Scl.Pack.ofLE cert65 (@Arith.Scl.RealTerm.zero) cert51
            (nat_lit 0) (nat_lit 11) (@Arith.Scl.Pack.zeroM cert65) (@Arith.Scl.Pack.atomP (nat_lit 4) (nat_lit 5) cert54
            (nat_lit 1) cert51 cert53 cert72) (((((((@Arith.Scl.Rules.mul_rules true (@S) cert50)).2).2).2).2).1
            (@Arith.Scl.chainWW (@Arith.Scl.RealTerm.zero) (@_root_.HMul.hMul ℝ ℝ ℝ cert20 cert96 (@P)) (@S)
            (((((((@Arith.Scl.Rules.mul_rules true cert96 (@P))).2).2).2).2).1 ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit
            100) (@Arith.Scl.Rules.powEven (nat_lit 50)))).1 cert120) (@hs)) ((((((@Arith.Scl.Rules.inv_rules true
            cert37)).2).2).2).1 (((((((@Arith.Scl.Rules.mul_rules true (@P) cert36)).2).2).2).2).1 cert120
            ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit 6) (@Arith.Scl.Rules.powEven (nat_lit 3)))).1))))) (@_root_.Eq.refl
            (@_root_.Bool) true))))))) (sum_sharp q hv h.ball)) ?_
    have hdn : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    exact (
        let cert30 := (@_root_.NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring ℝ
          (@_root_.NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing ℝ
          (@_root_.NonUnitalCommRing.toNonUnitalNonAssocCommRing ℝ (@_root_.CommRing.toNonUnitalCommRing ℝ
          (@_root_.Real.commRing)))));
        let cert33 := (@_root_.instHMul ℝ (@_root_.Distrib.toMul ℝ (@_root_.NonUnitalNonAssocSemiring.toDistrib ℝ cert30)));
        let cert39 := (@_root_.instHDiv ℝ (@_root_.DivInvMonoid.toDiv ℝ (@_root_.Real.instDivInvMonoid)));
        let cert42 := (@_root_.instHMul ℝ (@_root_.Real.instMul));
        let cert52 := (@_root_.instHPow ℝ ℕ (@_root_.NPow.toPow ℝ (@_root_.Monoid.toNPow ℝ (@_root_.Real.instMonoid))));
        let cert59 := (@_root_.HPow.hPow ℝ ℕ ℝ cert52 (@D) (nat_lit 6));
        let cert60 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 (@P) cert59);
        let cert61 := (@_root_.HDiv.hDiv ℝ ℝ ℝ cert39 (@S) cert60);
        let cert63 := (@_root_.instHAdd ℝ (@_root_.Real.instAdd));
        let cert65 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 (@D) (@m));
        let cert66 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert65 (@P));
        let cert86 := (@_root_.Nat.card (@ι));
        let cert87 := (@_root_.Nat.cast ℝ (@_root_.Real.instNatCast) cert86);
        let cert88 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 (2 : ℝ) cert87);
        let cert96 := (@_root_.Finset.univ (@_root_.Fin (@n)) (@_root_.Fin.fintype (@n)));
        let cert112 := (@_root_.Finset.sum (@_root_.Fin (@n)) ℝ (@_root_.Real.instAddCommMonoid) cert96 (@fun (xarg1 :
          (@_root_.Fin (@n))) => (@_root_.Nat.cast ℝ (@_root_.Real.instNatCast) (@_root_.MvPolynomial.totalDegree
          (@_root_.Int) (@ι) (@_root_.CommRing.toCommSemiring (@_root_.Int) (@_root_.Int.instCommRing)) (@q (@xarg1))))));
        let cert113 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert88 cert112);
        let cert114 := (@_root_.HAdd.hAdd ℝ ℝ ℝ cert63 cert66 cert113);
        let cert115 := (@_root_.HMul.hMul ℝ ℝ ℝ cert33 cert61 cert114);
        let cert118 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 (@m) (@S));
        let cert119 := (@_root_.HDiv.hDiv ℝ ℝ ℝ cert39 cert118 (@D));
        let cert120 := (@_root_.Neg.neg ℝ (@_root_.Real.instNeg) cert119);
        let cert121 := (@_root_.HAdd.hAdd ℝ ℝ ℝ cert63 cert120 cert113);
        let cert122 := (@_root_.HAdd.hAdd ℝ ℝ ℝ (@_root_.instHAdd ℝ (@_root_.AddZero.toAdd ℝ
          (@_root_.AddZeroClass.toAddZero ℝ (@_root_.AddMonoid.toAddZeroClass ℝ (@_root_.AddCommMonoid.toAddMonoid ℝ
          (@_root_.Real.instAddCommMonoid)))))) cert115 cert121);
        let cert149 := (@fun (xarg1 : (@_root_.Fin (@n))) => (@_root_.Nat.cast ℝ (@_root_.Real.instNatCast)
          (@_root_.MvPolynomial.totalDegree (@_root_.Int) (@ι) (@_root_.Int.instCommSemiring) (@q (@xarg1)))));
        let cert150 := (@_root_.Finset.sum (@_root_.Fin (@n)) ℝ (@_root_.NonUnitalNonAssocSemiring.toAddCommMonoid ℝ
          cert30) cert96 cert149);
        let cert151 := (@_root_.HMul.hMul ℝ ℝ ℝ cert33 cert150 (@S));
        let cert155 := (@_root_.HPow.hPow ℝ ℕ ℝ cert52 (@D) (nat_lit 3));
        let cert156 := (@_root_.HDiv.hDiv ℝ ℝ ℝ (@_root_.instHDiv ℝ (@_root_.DivInvMonoid.toDiv ℝ
          (@_root_.GroupWithZero.toDivInvMonoid ℝ (@_root_.DivisionSemiring.toGroupWithZero ℝ
          (@_root_.Semifield.toDivisionSemiring ℝ (@_root_.Field.toSemifield ℝ (@_root_.Real.instField))))))) cert151
          cert155);
        let cert157 := (@_root_.Neg.neg ℝ (@_root_.NegZeroClass.toNeg ℝ (@_root_.SubNegZeroMonoid.toNegZeroClass ℝ
          (@_root_.SubtractionMonoid.toSubNegZeroMonoid ℝ (@_root_.SubtractionCommMonoid.toSubtractionMonoid ℝ
          (@_root_.AddCommGroup.toDivisionAddCommMonoid ℝ (@_root_.Real.instAddCommGroup)))))) cert156);
        let cert158 := (@_root_.LT.lt ℝ (@_root_.Preorder.toLT ℝ (@_root_.Real.instPreorder)) cert122 cert157);
        let cert164 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) (@D));
        let cert165 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert118 cert164);
        let cert168 := (@Arith.Scl.RealTerm.scale (nat_lit 4) cert115);
        let cert203 := (@Arith.Scl.Rules.L true cert59);
        let cert205 := (@Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1));
        let cert206 := (@Arith.Scl.Rules.L true cert87);
        let cert207 := (@Arith.Scl.Rules.L true cert164);
        let cert208 := (@Arith.Scl.Rules.L true cert118);
        let cert209 := (@Arith.Scl.Rules.L true cert60);
        let cert210 := (@Arith.Scl.Rules.L true cert88);
        let cert211 := (@Arith.Scl.Rules.L true cert113);
        let cert212 := (@Arith.Scl.Rules.L true cert165);
        let cert213 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert60);
        let cert214 := (@Arith.Scl.Rules.L true cert213);
        let cert215 := (@Arith.Scl.Rules.L true (@S));
        let cert216 := (@_root_.Finset.sum (@_root_.Fin (@n)) ℝ (@_root_.Real.instAddCommMonoid) cert96 cert149);
        let cert217 := (@Arith.Scl.Rules.L true cert216);
        let cert218 := (@Arith.Scl.Rules.L true cert114);
        let cert220 := (@Arith.Scl.Rules.L true (@_root_.HMul.hMul ℝ ℝ ℝ cert42 (@S) cert213));
        let cert221 := (@Arith.Scl.Rules.L true cert115);
        let cert222 := (@Arith.Scl.Rules.L true (@m));
        let cert223 := (@Arith.Scl.Rules.L true (@D));
        let cert224 := (@Arith.Scl.Rules.L true cert65);
        let cert225 := (@Arith.Scl.Rules.L true (@P));
        let cert227 := (@Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1));
        let cert229 := (@Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1));
        let cert231 := (@Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1));
        let cert232 := (@Arith.Scl.Rules.L true (2 : ℝ));
        let cert237 := (@Arith.Scl.Rules.L true (1 : ℝ));
        let cert248 := (@Arith.Scl.Rules.L true (1000 : ℝ));
        let cert250 := (@Arith.Scl.Pack.Slots.nil (nat_lit 108304));
        let cert251 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 1) cert248 cert250);
        let cert252 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 108305) (1 : ℝ) cert251);
        let cert253 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 11729973025) cert237 cert252);
        let cert254 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 1270414728472625) cert232 cert253);
        let cert255 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 137592267167227650625) cert231 cert254);
        let cert256 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 14901930495546590700940625) cert229 cert255);
        let cert257 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 1613953582320173505865374390625) cert227
          cert256);
        let cert258 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 174799242733186391552749373376640625) cert225
          cert257);
        let cert259 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit 18931631984217752137120520883557062890625)
          cert224 cert258);
        let cert260 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          2050390402050703645210838014293647696369140625) cert223 cert259);
        let cert261 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          222067532494101458294559811138073513755259775390625) cert222 cert260);
        let cert262 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          24051024106773658440592300345309051907263409973681640625) cert221 cert261);
        let cert263 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          2604846165884121077408349088898696866816163617199590087890625) cert220 cert262);
        let cert264 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          282117863996079733288711248073173364160524600560801604468994140625) cert218 cert263);
        let cert265 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          30554775260095415513833871722565041205405616863737617772014410400390625) cert217 cert264);
        let cert266 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          3309234934544633977225777476912406787751455334427102692798020718414306640625) cert215 cert265);
        let cert267 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          358406689585856582903437829636998217147421369995127357143489633907861480712890625) cert214 cert266);
        let cert268 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          38817236515596197211356834138835091908151471477322268415425644800390937668609619140625) cert212 cert267);
        let cert269 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          4204100800821646138976001921406534629112345118351388280732674460106340504198764801025390625) cert211 cert268);
        let cert270 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          455325137232988385081795888097934733006012538043047107744752307401817208307247221775054931640625) cert210
          cert269);
        let cert271 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          49313988988018807046283903660446821258216187932752217004295398653153812745716410354347324371337890625) cert209
          cert270);
        let cert272 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          5340951577347376897147778185944692976371104234056728862650213151129823689424815823427586966037750244140625)
          cert208 cert271);
        let cert273 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          578451760584607654845590116428739972805872444069514019469331335333115554683154677756324806356718540191650390625)
          cert207 cert272);
        let cert274 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          62649217930115932058051637559814682754740015054948715878625930273253080149959067374398758152464401495456695556640625)
          cert206 cert273);
        let cert275 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          6785223547921206021547282605915729215752117330526220673234581378244674845641316791984257501702657003965437412261962890625)
          cert205 cert274);
        let cert276 := (@Arith.Scl.Pack.Slots.cons (nat_lit 108304) (nat_lit
          734873636357606218163678442633703052712033067482642330014671336170789509157182815155855008721906266814476698935031890869140625)
          cert203 cert275);
        let cert440 := (@Arith.Scl.Pack.Env.mk (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276);
        let cert447 := (@Arith.Scl.Pack.full (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276);
        let cert448 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          734873636357606218163678442633703052712033067482642330014671336170789509157182815155855008721906266814476698935031890869140625)
          cert203 cert275 cert447);
        let cert449 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          6785223547921206021547282605915729215752117330526220673234581378244674845641316791984257501702657003965437412261962890625)
          cert205 cert274 cert448);
        let cert450 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          62649217930115932058051637559814682754740015054948715878625930273253080149959067374398758152464401495456695556640625)
          cert206 cert273 cert449);
        let cert451 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          578451760584607654845590116428739972805872444069514019469331335333115554683154677756324806356718540191650390625)
          cert207 cert272 cert450);
        let cert452 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          5340951577347376897147778185944692976371104234056728862650213151129823689424815823427586966037750244140625)
          cert208 cert271 cert451);
        let cert453 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          49313988988018807046283903660446821258216187932752217004295398653153812745716410354347324371337890625) cert209
          cert270 cert452);
        let cert454 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          455325137232988385081795888097934733006012538043047107744752307401817208307247221775054931640625) cert210 cert269
          cert453);
        let cert455 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 4204100800821646138976001921406534629112345118351388280732674460106340504198764801025390625)
          cert211 cert268 cert454);
        let cert456 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 38817236515596197211356834138835091908151471477322268415425644800390937668609619140625) cert212
          cert267 cert455);
        let cert457 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 358406689585856582903437829636998217147421369995127357143489633907861480712890625) cert214
          cert266 cert456);
        let cert458 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 3309234934544633977225777476912406787751455334427102692798020718414306640625) cert215 cert265
          cert457);
        let cert461 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 30554775260095415513833871722565041205405616863737617772014410400390625) cert217 cert264
          cert458);
        let cert462 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 282117863996079733288711248073173364160524600560801604468994140625) cert218 cert263 cert461);
        let cert463 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 2604846165884121077408349088898696866816163617199590087890625) cert220 cert262 cert462);
        let cert464 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 24051024106773658440592300345309051907263409973681640625) cert221 cert261 cert463);
        let cert465 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 222067532494101458294559811138073513755259775390625) cert222 cert260 cert464);
        let cert466 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 2050390402050703645210838014293647696369140625) cert223 cert259 cert465);
        let cert503 := (@Arith.Scl.Pack.Slots.nil (nat_lit 12));
        let cert504 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cert224 cert503);
        let cert505 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 13) cert223 cert504);
        let cert506 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 169) cert222 cert505);
        let cert520 := (@Arith.Scl.Pack.Env.mk (nat_lit 12) (nat_lit 2197) cert506);
        let cert522 := (@Arith.Scl.Pack.full (nat_lit 12) (nat_lit 2197) cert506);
        let cert523 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert506 (nat_lit 169) cert222 cert505 cert522);
        let cert524 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert506 (nat_lit 13) cert223 cert504 cert523);
        let cert528 := (@_root_.Eq.refl (@_root_.Bool) true);
        let cert531 := (@Arith.Scl.Pack.zeroM cert520);
        let cert538 := (@Arith.Scl.Pack.Slots.nil (nat_lit 20));
        let cert539 := (@Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) cert231 cert538);
        let cert540 := (@Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 21) cert229 cert539);
        let cert541 := (@Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 441) cert205 cert540);
        let cert557 := (@Arith.Scl.Pack.Env.mk (nat_lit 20) (nat_lit 9261) cert541);
        let cert559 := (@Arith.Scl.Pack.full (nat_lit 20) (nat_lit 9261) cert541);
        let cert560 := (@Arith.Scl.Pack.tail (nat_lit 20) (nat_lit 9261) cert541 (nat_lit 441) cert205 cert540 cert559);
        let cert561 := (@Arith.Scl.Pack.tail (nat_lit 20) (nat_lit 9261) cert541 (nat_lit 21) cert229 cert539 cert560);
        let cert563 := (@Arith.Scl.Pack.zeroM cert557);
        let cert569 := (@Arith.Scl.Rules.Scale.linear cert232 (1 : ℝ) false (nat_lit 1) (nat_lit 0)
          (@Arith.Scl.Rules.Scale.logTwo));
        let cert570 := (@Arith.Scl.RealTerm.eqGe cert232 (1 : ℝ) cert569);
        let cert571 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) (1 : ℝ) cert232 (@Arith.Scl.Rules.one_rule) cert570);
        let cert573 := (@Arith.Scl.Rules.Scale.K2 true);
        let cert574 := (@Arith.Scl.RealTerm.eqGe cert205 cert232 cert573);
        let cert582 := (@Arith.Scl.Pack.Slots.nil (nat_lit 16));
        let cert583 := (@Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) cert229 cert582);
        let cert584 := (@Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 17) cert227 cert583);
        let cert594 := (@Arith.Scl.Pack.Env.mk (nat_lit 16) (nat_lit 289) cert584);
        let cert596 := (@Arith.Scl.Pack.full (nat_lit 16) (nat_lit 289) cert584);
        let cert597 := (@Arith.Scl.Pack.tail (nat_lit 16) (nat_lit 289) cert584 (nat_lit 17) cert227 cert583 cert596);
        let cert604 := (@Arith.Scl.Pack.Slots.nil (nat_lit 3400));
        let cert605 := (@Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) cert232 cert604);
        let cert606 := (@Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 3401) cert227 cert605);
        let cert619 := (@Arith.Scl.Pack.Env.mk (nat_lit 3400) (nat_lit 11566801) cert606);
        let cert621 := (@Arith.Scl.Pack.full (nat_lit 3400) (nat_lit 11566801) cert606);
        let cert624 := (@Arith.Scl.Pack.tail (nat_lit 3400) (nat_lit 11566801) cert606 (nat_lit 3401) cert227 cert605
          cert621);
        let cert628 := (@Arith.Scl.RealTerm.scale (nat_lit 594) cert232);
        let cert629 := (@Arith.Scl.RealTerm.scale (nat_lit 256) cert227);
        let cert639 := ((@Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) cert528
          cert528)).1;
        let cert646 := (@Arith.Scl.RealTerm.scale (nat_lit 3) cert227);
        let cert651 := (@Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5) cert528);
        let cert658 := (@Arith.Scl.RealTerm.scale (nat_lit 3) cert205);
        let cert659 := (@Arith.Scl.RealTerm.add cert658 cert229);
        let cert667 := (@Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) cert528
          cert528);
        let cert674 := (@Arith.Scl.Rules.Scale.nat (nat_lit 1000));
        let cert675 := (@Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1) cert674);
        let cert684 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4004));
        let cert685 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (1 : ℝ) cert684);
        let cert686 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 4005) (1000 : ℝ) cert685);
        let cert697 := (@Arith.Scl.Pack.Env.mk (nat_lit 4004) (nat_lit 16040025) cert686);
        let cert699 := (@Arith.Scl.Pack.full (nat_lit 4004) (nat_lit 16040025) cert686);
        let cert702 := (@Arith.Scl.Pack.tail (nat_lit 4004) (nat_lit 16040025) cert686 (nat_lit 4005) (1000 : ℝ) cert685
          cert699);
        let cert713 := (@Arith.Scl.Pack.concludeLT (nat_lit 4004) (nat_lit 16040025) cert686 (nat_lit 64192184055)
          (@Arith.Scl.RealTerm.zero) (1000 : ℝ) (nat_lit 0) (nat_lit 32076045) (@Arith.Scl.Pack.zeroP cert697)
          (@Arith.Scl.Pack.atomM (nat_lit 4004) (nat_lit 16040025) cert686 (nat_lit 4005) (1000 : ℝ) cert685 cert699)
          (nat_lit 0) cert528 (@Arith.Scl.Pack.sum cert697 (nat_lit 32080051000) (nat_lit 32112133055) true false
          (@Arith.Scl.Pack.mul cert697 (nat_lit 32080051) true (nat_lit 999) (@Arith.Scl.Pack.ofLT cert697
          (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit 32080051) (@Arith.Scl.Pack.zeroM cert697)
          (@Arith.Scl.Pack.atomP (nat_lit 4004) (nat_lit 16040025) cert686 (nat_lit 1) (1 : ℝ) cert684 cert702)
          (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.ofEqRev cert697 (@Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
          (1000 : ℝ) (nat_lit 32080049000) (nat_lit 32084055) (@Arith.Scl.Pack.scaleM cert697 (1 : ℝ) (nat_lit 32080049)
          (nat_lit 1000) (@Arith.Scl.Pack.atomM (nat_lit 4004) (nat_lit 16040025) cert686 (nat_lit 1) (1 : ℝ) cert684
          cert702)) (@Arith.Scl.Pack.atomP (nat_lit 4004) (nat_lit 16040025) cert686 (nat_lit 4005) (1000 : ℝ) cert685
          cert699) (@Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000) (nat_lit 0) cert674))));
        let cert714 := (@Arith.Scl.liftLe true (1000 : ℝ) (@D) (@hd) cert713);
        let cert715 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) cert248 cert223 (@Arith.Scl.chainSW
          (@Arith.Scl.RealTerm.zero) cert231 cert248 (@Arith.Scl.Pack.concludeLT (nat_lit 20) (nat_lit 9261) cert541
          (nat_lit 166699) (@Arith.Scl.RealTerm.zero) cert231 (nat_lit 0) (nat_lit 18521) (@Arith.Scl.Pack.zeroP cert557)
          (@Arith.Scl.Pack.atomM (nat_lit 20) (nat_lit 9261) cert541 (nat_lit 1) cert231 cert538 cert561) (nat_lit 0)
          cert528 (@Arith.Scl.Pack.sum cert557 (nat_lit 56889) (nat_lit 109810) true false (@Arith.Scl.Pack.mul cert557
          (nat_lit 18963) true (nat_lit 2) (@Arith.Scl.Pack.ofLT cert557 (@Arith.Scl.RealTerm.zero) cert205 (nat_lit 0)
          (nat_lit 18963) cert563 (@Arith.Scl.Pack.atomP (nat_lit 20) (nat_lit 9261) cert541 (nat_lit 441) cert205 cert540
          cert559) (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) cert232 cert205 cert571 cert574))) (@Arith.Scl.Pack.sum
          cert557 (nat_lit 18543) (nat_lit 91267) false false (@Arith.Scl.Pack.ofLE cert557 (@Arith.Scl.RealTerm.zero)
          cert229 (nat_lit 0) (nat_lit 18543) cert563 (@Arith.Scl.Pack.atomP (nat_lit 20) (nat_lit 9261) cert541 (nat_lit
          21) cert229 cert539 cert560) (@Arith.Scl.RealTerm.weaken (@Arith.Scl.RealTerm.zero) cert229
          (@Arith.Scl.Pack.concludeLT (nat_lit 16) (nat_lit 289) cert584 (nat_lit 4047) (@Arith.Scl.RealTerm.zero) cert229
          (nat_lit 0) (nat_lit 577) (@Arith.Scl.Pack.zeroP cert594) (@Arith.Scl.Pack.atomM (nat_lit 16) (nat_lit 289)
          cert584 (nat_lit 1) cert229 cert582 cert597) (nat_lit 0) cert528 (@Arith.Scl.Pack.sum cert594 (nat_lit 1785)
          (nat_lit 2262) true false (@Arith.Scl.Pack.mul cert594 (nat_lit 595) true (nat_lit 2) (@Arith.Scl.Pack.ofLT
          cert594 (@Arith.Scl.RealTerm.zero) cert227 (nat_lit 0) (nat_lit 595) (@Arith.Scl.Pack.zeroM cert594)
          (@Arith.Scl.Pack.atomP (nat_lit 16) (nat_lit 289) cert584 (nat_lit 17) cert227 cert583 cert596)
          (@Arith.Scl.Pack.concludeLT (nat_lit 3400) (nat_lit 11566801) cert606 (nat_lit 33405791944)
          (@Arith.Scl.RealTerm.zero) cert227 (nat_lit 0) (nat_lit 23130201) (@Arith.Scl.Pack.zeroP cert619)
          (@Arith.Scl.Pack.atomM (nat_lit 3400) (nat_lit 11566801) cert606 (nat_lit 3401) cert227 cert605 cert621) (nat_lit
          255) cert528 (@Arith.Scl.Pack.sum cert619 (nat_lit 13741360182) (nat_lit 19664431762) true false
          (@Arith.Scl.Pack.mul cert619 (nat_lit 23133603) true (nat_lit 593) (@Arith.Scl.Pack.ofLT cert619
          (@Arith.Scl.RealTerm.zero) cert232 (nat_lit 0) (nat_lit 23133603) (@Arith.Scl.Pack.zeroM cert619)
          (@Arith.Scl.Pack.atomP (nat_lit 3400) (nat_lit 11566801) cert606 (nat_lit 1) cert232 cert604 cert624) cert571))
          (@Arith.Scl.Pack.ofLE cert619 cert628 cert629 (nat_lit 13741358994) (nat_lit 5923072768) (@Arith.Scl.Pack.scaleM
          cert619 cert232 (nat_lit 23133601) (nat_lit 594) (@Arith.Scl.Pack.atomM (nat_lit 3400) (nat_lit 11566801) cert606
          (nat_lit 1) cert232 cert604 cert624)) (@Arith.Scl.Pack.scaleP cert619 cert227 (nat_lit 23137003) (nat_lit 256)
          (@Arith.Scl.Pack.atomP (nat_lit 3400) (nat_lit 11566801) cert606 (nat_lit 3401) cert227 cert605 cert621))
          cert639))))) (@Arith.Scl.Pack.ofEqRev cert594 cert646 cert229 (nat_lit 1683) (nat_lit 579)
          (@Arith.Scl.Pack.scaleM cert594 cert227 (nat_lit 561) (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 16) (nat_lit
          289) cert584 (nat_lit 17) cert227 cert583 cert596)) (@Arith.Scl.Pack.atomP (nat_lit 16) (nat_lit 289) cert584
          (nat_lit 1) cert229 cert582 cert597) cert651))))) (@Arith.Scl.Pack.ofEqRev cert557 cert659 cert231 (nat_lit
          72744) (nat_lit 18523) (@Arith.Scl.Pack.addM cert557 cert658 cert229 (nat_lit 54243) (nat_lit 18501)
          (@Arith.Scl.Pack.scaleM cert557 cert205 (nat_lit 18081) (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 20) (nat_lit
          9261) cert541 (nat_lit 441) cert205 cert540 cert559)) (@Arith.Scl.Pack.atomM (nat_lit 20) (nat_lit 9261) cert541
          (nat_lit 21) cert229 cert539 cert560)) (@Arith.Scl.Pack.atomP (nat_lit 20) (nat_lit 9261) cert541 (nat_lit 1)
          cert231 cert538 cert561) cert667)))) (@Arith.Scl.RealTerm.eqGe cert248 cert231 cert675)) cert714);
        let cert720 := (@Arith.Scl.Rules.log_one_rule true);
        let cert721 := (@Arith.Scl.RealTerm.eqGe cert237 (@Arith.Scl.RealTerm.zero) cert720);
        let cert724 := (@Arith.Scl.liftLe true (1 : ℝ) (@m) (@hm) (@Arith.Scl.Rules.one_rule));
        let cert727 := (@Arith.Scl.RealTerm.add cert223 cert222);
        let cert733 := (@Arith.Scl.Rules.mul_rules true (@D) (@m));
        let cert746 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) (1000 : ℝ) (@D) cert713 (@hd));
        let cert747 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) (1 : ℝ) (@m) (@Arith.Scl.Rules.one_rule) (@hm));
        let cert748 := ((cert733).1 cert746 cert747);
        let cert749 := ((((((((((((cert733).2).2).2).2).2).2).2).2).2).2).1 cert748);
        let cert755 := (@Arith.Scl.Rules.weak_le true cert216 cert65 (@hd') (@hdn) (@Arith.Scl.RealTerm.weaken
          (@Arith.Scl.RealTerm.zero) cert224 (@Arith.Scl.Pack.concludeLT (nat_lit 12) (nat_lit 2197) cert506 (nat_lit
          21971) (@Arith.Scl.RealTerm.zero) cert224 (nat_lit 0) (nat_lit 4393) (@Arith.Scl.Pack.zeroP cert520)
          (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert506 (nat_lit 1) cert224 cert503 cert524) (nat_lit 0)
          cert528 (@Arith.Scl.Pack.sum cert520 (nat_lit 4407) (nat_lit 17564) true false (@Arith.Scl.Pack.ofLT cert520
          (@Arith.Scl.RealTerm.zero) cert223 (nat_lit 0) (nat_lit 4407) cert531 (@Arith.Scl.Pack.atomP (nat_lit 12)
          (nat_lit 2197) cert506 (nat_lit 13) cert223 cert504 cert523) cert715) (@Arith.Scl.Pack.sum cert520 (nat_lit 4563)
          (nat_lit 13001) false false (@Arith.Scl.Pack.ofLE cert520 (@Arith.Scl.RealTerm.zero) cert222 (nat_lit 0) (nat_lit
          4563) cert531 (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert506 (nat_lit 169) cert222 cert505 cert522)
          (@Arith.Scl.chainWW (@Arith.Scl.RealTerm.zero) cert237 cert222 cert721 cert724)) (@Arith.Scl.Pack.ofEqRev cert520
          cert727 cert224 (nat_lit 8606) (nat_lit 4395) (@Arith.Scl.Pack.addM cert520 cert223 cert222 (nat_lit 4381)
          (nat_lit 4225) (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert506 (nat_lit 13) cert223 cert504 cert523)
          (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert506 (nat_lit 169) cert222 cert505 cert522))
          (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert506 (nat_lit 1) cert224 cert503 cert524) cert749))))));
        let cert758 := (@Arith.Scl.Pack.zeroM cert440);
        let cert759 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 18931631984217752137120520883557062890625) cert224 cert258 cert466);
        let cert760 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 174799242733186391552749373376640625) cert225 cert257 cert759);
        let cert761 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1613953582320173505865374390625) cert227 cert256 cert760);
        let cert762 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 14901930495546590700940625) cert229 cert255 cert761);
        let cert763 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 137592267167227650625) cert231 cert254 cert762);
        let cert764 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1270414728472625) cert232 cert253 cert763);
        let cert765 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 11729973025) cert237 cert252 cert764);
        let cert775 := (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1270414728472625) cert232 cert253 cert763);
        let cert780 := (@Arith.Scl.RealTerm.neg cert209);
        let cert784 := (@Arith.Scl.Rules.inv_rules true cert60);
        let cert788 := (@Arith.Scl.RealTerm.neg cert223);
        let cert790 := (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 2050390402050703645210838014293647696369140625) cert223 cert259 cert465);
        let cert793 := (@Arith.Scl.Rules.inv_rules true (@D));
        let cert800 := (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1270414728472625) cert232 cert253 cert763);
        let cert801 := (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          6785223547921206021547282605915729215752117330526220673234581378244674845641316791984257501702657003965437412261962890625)
          cert205 cert274 cert448);
        let cert804 := (@Arith.Scl.RealTerm.scale (nat_lit 6) cert223);
        let cert810 := ((@Arith.Scl.Rules.npowLit true (@D) (nat_lit 6) cert528)).2;
        let cert816 := (@Arith.Scl.Pack.tail (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 108305) (1 : ℝ) cert251 cert765);
        let cert850 := (@Arith.Scl.liftLe true (1 : ℝ) (@P) (@hp) (@Arith.Scl.Rules.one_rule));
        let cert861 := (@Arith.Scl.RealTerm.add cert225 cert203);
        let cert866 := (@Arith.Scl.Rules.mul_rules true (@P) cert59);
        let cert879 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) (1 : ℝ) (@P) (@Arith.Scl.Rules.one_rule) (@hp));
        let cert882 := ((cert866).1 cert879 ((cert810).1 cert746));
        let cert883 := ((((((((((((cert866).2).2).2).2).2).2).2).2).2).2).1 cert882);
        let cert886 := (@Arith.Scl.RealTerm.add cert215 cert214);
        let cert891 := (@Arith.Scl.Rules.mul_rules true (@S) cert213);
        let cert907 := (@_root_.HPow.hPow ℝ ℕ ℝ cert52 (@D) (nat_lit 100));
        let cert908 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert907 (@P));
        let cert909 := (@Arith.Scl.Rules.mul_rules true cert907 (@P));
        let cert912 := ((@Arith.Scl.Rules.npowLit true (@D) (nat_lit 100) cert528)).2;
        let cert915 := ((cert909).1 ((cert912).1 cert746) cert879);
        let cert918 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) cert908 (@S) cert915 (@hs));
        let cert922 := ((cert891).1 cert918 (((cert784).2).1 cert882));
        let cert923 := ((((((((((((cert891).2).2).2).2).2).2).2).2).2).2).1 cert922);
        let cert926 := (@Arith.Scl.RealTerm.add cert208 cert207);
        let cert931 := (@Arith.Scl.Rules.mul_rules true cert118 cert164);
        let cert944 := (@Arith.Scl.Rules.mul_rules true (@m) (@S));
        let cert946 := ((cert944).1 cert747 cert918);
        let cert950 := ((cert931).1 cert946 (((cert793).2).1 cert746));
        let cert951 := ((((((((((((cert931).2).2).2).2).2).2).2).2).2).2).1 cert950);
        let cert957 := (@Arith.Scl.RealTerm.add cert222 cert215);
        let cert973 := ((((((((((((cert944).2).2).2).2).2).2).2).2).2).2).1 cert946);
        let cert976 := (@Arith.Scl.RealTerm.add cert220 cert218);
        let cert981 := (@Arith.Scl.Rules.mul_rules true cert61 cert114);
        let cert994 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cert114 cert503);
        let cert995 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 13) cert113 cert994);
        let cert996 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 169) cert66 cert995);
        let cert1001 := (@Arith.Scl.Pack.Env.mk (nat_lit 12) (nat_lit 2197) cert996);
        let cert1003 := (@Arith.Scl.Pack.full (nat_lit 12) (nat_lit 2197) cert996);
        let cert1004 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 169) cert66 cert995 cert1003);
        let cert1005 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 13) cert113 cert994 cert1004);
        let cert1007 := (@Arith.Scl.Pack.zeroM cert1001);
        let cert1009 := (@Arith.Scl.Rules.mul_rules true cert65 (@P));
        let cert1011 := ((cert1009).1 cert748 cert879);
        let cert1014 := (@Arith.Scl.Rules.mul_rules true cert88 cert112);
        let cert1018 := ((((cert1014).2).2).2).2;
        let cert1021 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cert88 cert503);
        let cert1022 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 13) cert87 cert1021);
        let cert1033 := (@Arith.Scl.Pack.Env.mk (nat_lit 12) (nat_lit 169) cert1022);
        let cert1034 := (@Arith.Scl.Pack.zeroP cert1033);
        let cert1035 := (@Arith.Scl.Pack.full (nat_lit 12) (nat_lit 169) cert1022);
        let cert1036 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 169) cert1022 (nat_lit 13) cert87 cert1021 cert1035);
        let cert1037 := (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 169) cert1022 (nat_lit 1) cert88 cert503 cert1036);
        let cert1038 := (@Arith.Scl.Pack.zeroM cert1033);
        let cert1039 := (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 169) cert1022 (nat_lit 13) cert87 cert1021 cert1035);
        let cert1042 := ((@Arith.Scl.Rules.nat_rules cert86)).1;
        let cert1045 := (@Arith.Scl.RealTerm.scale (nat_lit 2) cert87);
        let cert1046 := (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 169) cert1022 (nat_lit 13) cert87 cert1021 cert1035);
        let cert1048 := (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 169) cert1022 (nat_lit 1) cert88 cert503 cert1036);
        let cert1051 := (@Arith.Scl.Rules.Scale.left (2 : ℝ) cert87 false (nat_lit 2) (nat_lit 1)
          (@Arith.Scl.Rules.Scale.nat (nat_lit 2)));
        let cert1052 := (@Arith.Scl.Rules.Scale.linear cert88 cert87 false (nat_lit 2) (nat_lit 0) cert1051);
        let cert1053 := (@Arith.Scl.Pack.ofEqRev cert1033 cert1045 cert88 (nat_lit 650) (nat_lit 339)
          (@Arith.Scl.Pack.scaleM cert1033 cert87 (nat_lit 325) (nat_lit 2) cert1046) cert1048 cert1052);
        let cert1058 := (@Arith.Scl.RealTerm.add cert66 cert113);
        let cert1064 := (@Arith.Scl.Rules.add_rule cert66 cert113);
        let cert1068 := (@Arith.Scl.Pack.concludeLT (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 21971)
          (@Arith.Scl.RealTerm.zero) cert114 (nat_lit 0) (nat_lit 4393) (@Arith.Scl.Pack.zeroP cert1001)
          (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 1) cert114 cert503 cert1005) (nat_lit 0)
          cert528 (@Arith.Scl.Pack.sum cert1001 (nat_lit 4563) (nat_lit 17408) true false (@Arith.Scl.Pack.ofLT cert1001
          (@Arith.Scl.RealTerm.zero) cert66 (nat_lit 0) (nat_lit 4563) cert1007 (@Arith.Scl.Pack.atomP (nat_lit 12)
          (nat_lit 2197) cert996 (nat_lit 169) cert66 cert995 cert1003) cert1011) (@Arith.Scl.Pack.sum cert1001 (nat_lit
          4407) (nat_lit 13001) false false (@Arith.Scl.Pack.ofLE cert1001 (@Arith.Scl.RealTerm.zero) cert113 (nat_lit 0)
          (nat_lit 4407) cert1007 (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 13) cert113 cert994
          cert1004) ((cert1018).1 (@Arith.Scl.Pack.concludeLE (nat_lit 12) (nat_lit 169) cert1022 (nat_lit 1691)
          (@Arith.Scl.RealTerm.zero) cert88 (nat_lit 0) (nat_lit 337) cert1034 cert1037 (nat_lit 0) cert528 false
          (@Arith.Scl.Pack.sum cert1033 (nat_lit 702) (nat_lit 989) false false (@Arith.Scl.Pack.mul cert1033 (nat_lit 351)
          false (nat_lit 1) (@Arith.Scl.Pack.ofLE cert1033 (@Arith.Scl.RealTerm.zero) cert87 (nat_lit 0) (nat_lit 351)
          cert1038 cert1039 cert1042)) cert1053)) (@hdn))) (@Arith.Scl.Pack.ofEqRev cert1001 cert1058 cert114 (nat_lit
          8606) (nat_lit 4395) (@Arith.Scl.Pack.addM cert1001 cert66 cert113 (nat_lit 4225) (nat_lit 4381)
          (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 169) cert66 cert995 cert1003)
          (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 13) cert113 cert994 cert1004))
          (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert996 (nat_lit 1) cert114 cert503 cert1005) cert1064))));
        let cert1070 := ((((((((((((cert981).2).2).2).2).2).2).2).2).2).2).1 ((cert981).1 cert922 cert1068));
        let cert1077 := (@Arith.Scl.Rules.weak_le true cert87 (@D) (@hn) cert1042 (@Arith.Scl.RealTerm.weaken
          (@Arith.Scl.RealTerm.zero) cert223 cert715));
        let cert1082 := (@Arith.Scl.RealTerm.scale (nat_lit 2) cert232);
        let cert1083 := (@Arith.Scl.RealTerm.add cert221 cert1082);
        let cert1092 := (@Arith.Scl.RealTerm.add cert206 cert205);
        let cert1098 := ((@Arith.Scl.Rules.Scale.lift true cert88 cert87 false (nat_lit 2) (nat_lit 1) cert1051 cert528)).1;
        let cert1102 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert216 cert87);
        let cert1107 := (((((@Arith.Scl.Rules.mul_rules true cert216 cert87)).2).2).2).2;
        let cert1137 := (@Arith.Scl.Pack.Slots.nil (nat_lit 42627112));
        let cert1138 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit 1) (1 : ℝ) cert1137);
        let cert1139 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit 42627113) cert248 cert1138);
        let cert1140 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit 1817070762714769) cert237 cert1139);
        let cert1141 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit 77456480731238644931897) cert232 cert1140);
        let cert1142 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit 3301746156712832347478850723361) cert231
          cert1141);
        let cert1143 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit 140743906519513613026036234894841086793)
          cert229 cert1142);
        let cert1144 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          5999506407268743487499118526956934123768018609) cert227 cert1143);
        let cert1145 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          255741637566868750009639012848986777027415315031945817) cert225 cert1144);
        let cert1146 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          10901527683367959262829633289922211279853436731797352951136321) cert223 cert1145);
        let cert1147 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          464700652431554220076035477998075861436187071004676457348971433671273) cert222 cert1146);
        let cert1148 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          19808847222373586504808032912632993528012688564855366875854285736877359024849) cert114 cert1147);
        let cert1149 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          844393968947855000155727062274525742646865540887897552473497609640159450293808130937) cert221 cert1148);
        let cert1150 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          35994077130858706199253195080734245853216856507234529301711212111360966225692042397770294881) cert220 cert1149);
        let cert1151 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          1534323593187829856189366462317502820954856355838671598045854932037952491091758194490545307935708553) cert218
          cert1150);
        let cert1152 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          65403785185383653504557873587618434626661429779103263979791237369589121126399869925224452272995245223797489)
          cert113 cert1151);
        let cert1153 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          2787974541725074946291634492459126413713809579935399872335390791763298229825734538487844277404075166617525852719257)
          cert215 cert1152);
        let cert1154 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          118843305831237984669042434464752829518663310624388823058226277179653582895481556480124187139306858787899102304285125415041)
          cert214 cert1153);
        let cert1155 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          5065947026961740502379539455724113380961796550939922916440017096906414578940559497494135979220380211226818066523322425286124606633)
          cert66 cert1154);
        let cert1156 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          215946696370312159071609397267110277915070550259926350370378166511761684681346649982905751223592799166929442352131182158105690939025440529)
          cert212 cert1155);
        let cert1157 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          9205184228153986250019468869167001000147116748902059908915701956629681161982132640992771525757978516075007202171281692677155153600913563304462777)
          cert209 cert1156);
        let cert1158 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          392390428279337753280026151685963967504384162279640733670119334779574518045783672068587304011667760856301648482769070068580365251078499366211988199472801)
          cert208 cert1157);
        let cert1159 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          16726471126381725974233795410872726556737711680904583153559081607133753072658159762822614758470714960478547131961275702718292979138996564353946802933593628653513)
          cert207 cert1158);
        let cert1160 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          713001174795511114238699085398153143552159347183339608304659323843512098342296586581892798264798873811109562669939211003927081988864649255327462364639027104693336497969)
          cert205 cert1159);
        let cert1161 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          30393181647141004159408934886263724041503117886390449200578451423980984532904189275740628065519785516218907983312080450595243167699598145512209590220715012601825685245948833497)
          cert203 cert1160);
        let cert1162 := (@Arith.Scl.Pack.Slots.cons (nat_lit 42627112) (nat_lit
          1295573588502205711236594680606405912517970095995486840193817314215048337535359094430383911239883300935626723341246167632614347772008720203339401082022113782974447491281493717694804161)
          cert1102 cert1161);
        let cert1317 := (@Arith.Scl.Pack.Env.mk (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162);
        let cert1319 := (@Arith.Scl.Pack.full (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162);
        let cert1321 := (@Arith.Scl.Pack.zeroM cert1317);
        let cert1322 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          1295573588502205711236594680606405912517970095995486840193817314215048337535359094430383911239883300935626723341246167632614347772008720203339401082022113782974447491281493717694804161)
          cert1102 cert1161 cert1319);
        let cert1323 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          30393181647141004159408934886263724041503117886390449200578451423980984532904189275740628065519785516218907983312080450595243167699598145512209590220715012601825685245948833497)
          cert203 cert1160 cert1322);
        let cert1324 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          713001174795511114238699085398153143552159347183339608304659323843512098342296586581892798264798873811109562669939211003927081988864649255327462364639027104693336497969)
          cert205 cert1159 cert1323);
        let cert1325 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          16726471126381725974233795410872726556737711680904583153559081607133753072658159762822614758470714960478547131961275702718292979138996564353946802933593628653513)
          cert207 cert1158 cert1324);
        let cert1326 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          392390428279337753280026151685963967504384162279640733670119334779574518045783672068587304011667760856301648482769070068580365251078499366211988199472801)
          cert208 cert1157 cert1325);
        let cert1327 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          9205184228153986250019468869167001000147116748902059908915701956629681161982132640992771525757978516075007202171281692677155153600913563304462777)
          cert209 cert1156 cert1326);
        let cert1328 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          215946696370312159071609397267110277915070550259926350370378166511761684681346649982905751223592799166929442352131182158105690939025440529)
          cert212 cert1155 cert1327);
        let cert1329 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          5065947026961740502379539455724113380961796550939922916440017096906414578940559497494135979220380211226818066523322425286124606633)
          cert66 cert1154 cert1328);
        let cert1330 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          118843305831237984669042434464752829518663310624388823058226277179653582895481556480124187139306858787899102304285125415041)
          cert214 cert1153 cert1329);
        let cert1331 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          2787974541725074946291634492459126413713809579935399872335390791763298229825734538487844277404075166617525852719257)
          cert215 cert1152 cert1330);
        let cert1332 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          65403785185383653504557873587618434626661429779103263979791237369589121126399869925224452272995245223797489)
          cert113 cert1151 cert1331);
        let cert1333 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          1534323593187829856189366462317502820954856355838671598045854932037952491091758194490545307935708553) cert218
          cert1150 cert1332);
        let cert1334 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 35994077130858706199253195080734245853216856507234529301711212111360966225692042397770294881)
          cert220 cert1149 cert1333);
        let cert1335 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 844393968947855000155727062274525742646865540887897552473497609640159450293808130937) cert221
          cert1148 cert1334);
        let cert1336 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 19808847222373586504808032912632993528012688564855366875854285736877359024849) cert114 cert1147
          cert1335);
        let cert1337 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 464700652431554220076035477998075861436187071004676457348971433671273) cert222 cert1146
          cert1336);
        let cert1338 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 10901527683367959262829633289922211279853436731797352951136321) cert223 cert1145 cert1337);
        let cert1339 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 255741637566868750009639012848986777027415315031945817) cert225 cert1144 cert1338);
        let cert1340 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 5999506407268743487499118526956934123768018609) cert227 cert1143 cert1339);
        let cert1341 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 140743906519513613026036234894841086793) cert229 cert1142 cert1340);
        let cert1342 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 3301746156712832347478850723361) cert231 cert1141 cert1341);
        let cert1343 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 77456480731238644931897) cert232 cert1140 cert1342);
        let cert1344 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 1817070762714769) cert237 cert1139 cert1343);
        let cert1345 := (@Arith.Scl.Pack.tail (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 42627113) cert248 cert1138 cert1344);
        let cert1346 := (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 1) (1 : ℝ) cert1137 cert1345);
        let cert1353 := (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 77456480731238644931897) cert232 cert1140 cert1342);
        let cert1368 := (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 10901527683367959262829633289922211279853436731797352951136321) cert223 cert1145 cert1337);
        let cert1376 := (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 77456480731238644931897) cert232 cert1140 cert1342);
        let cert1385 := (@Arith.Scl.RealTerm.scale (nat_lit 2) cert1102);
        let cert1392 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert88 (1 : ℝ));
        let cert1393 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert216 cert1392);
        let cert1395 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert216 (1 : ℝ));
        let cert1397 := (@Arith.Scl.Monomial.Proof.single cert216);
        let cert1398 := (@Arith.Scl.Monomial.Proof.single cert88);
        let cert1414 := (@Arith.Scl.Monomial.Proof.dist cert216 cert88 cert1045 cert113 cert1385
          (@Arith.Scl.Monomial.Proof.join (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert216 cert88) cert113 cert1393
          (@Arith.Scl.Monomial.Proof.merge cert216 cert88 cert1395 cert1392 cert1393 cert1397 cert1398
          (@Arith.Scl.Monomial.Proof.takeL cert216 (1 : ℝ) cert1392 cert1392 (@Arith.Scl.Monomial.Proof.left cert1392)))
          (@Arith.Scl.Monomial.Proof.merge cert88 cert216 cert1392 cert1395 cert1393 cert1398 cert1397
          (@Arith.Scl.Monomial.Proof.takeR cert216 cert1392 (1 : ℝ) cert1392 (@Arith.Scl.Monomial.Proof.right cert1392))))
          (@Arith.Scl.Monomial.Proof.scale cert216 (nat_lit 2) cert87 cert1102 (@Arith.Scl.Monomial.Proof.rfl' cert1102))
          cert1052);
        let cert1447 := (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 1817070762714769) cert237 cert1139 cert1343);
        let cert1457 := (@Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ));
        let cert1461 := (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 19808847222373586504808032912632993528012688564855366875854285736877359024849) cert114 cert1147
          cert1335);
        let cert1512 := (@Arith.Scl.RealTerm.scale (nat_lit 2) cert66);
        let cert1516 := (@Arith.Scl.Rules.L true cert66);
        let cert1517 := (@Arith.Scl.RealTerm.scale (nat_lit 1) cert232);
        let cert1518 := (@Arith.Scl.RealTerm.add cert1516 cert1517);
        let cert1543 := (@Arith.Scl.Pack.Slots.nil (nat_lit 33968));
        let cert1544 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 1) (1 : ℝ) cert1543);
        let cert1545 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 33969) cert248 cert1544);
        let cert1546 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 1153892961) cert221 cert1545);
        let cert1547 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 39196589992209) cert220 cert1546);
        let cert1548 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 1331468965445347521) cert218 cert1547);
        let cert1549 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 45228669287213009940849) cert232 cert1548);
        let cert1550 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 1536372667017338734680699681) cert231
          cert1549);
        let cert1551 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 52189043125911979478368687463889) cert229
          cert1550);
        let cert1552 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 1772809605944104030900705944460845441) cert227
          cert1551);
        let cert1553 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit 60220569504315269825666080227390458785329)
          cert215 cert1552);
        let cert1554 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          2045632525492085400708051079244226494478840801) cert214 cert1553);
        let cert1555 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          69488091258440648976651787110847129790951743169169) cert212 cert1554);
        let cert1556 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          2360440971957970405087884556368366151868839763713501761) cert225 cert1555);
        let cert1557 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          80181819376440296690430350495277029812832617933583941319409) cert224 cert1556);
        let cert1558 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          2723696222398300438277228575974065425712111198585912902679004321) cert209 cert1557);
        let cert1559 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          92521236978647867587839177497263028446014705304764875391103097780049) cert223 cert1558);
        let cert1560 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          3142853898927689414091309020404527813282673524497558052160381128490484481) cert1516 cert1559);
        let cert1561 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          106759604092674681707267676114121405289399136953657549473835986553693267335089) cert222 cert1560);
        let cert1562 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          3626516991424066262914175689920590016275599283178793298076734627242406598105638241) cert208 cert1561);
        let cert1563 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          123189155681684106884931634010912522262865832050300429542368598552797309731050425408529) cert207 cert1562);
        let cert1564 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          4184612429351127426774242675716687468747289448916655291124718924239971814254051900702321601) cert205 cert1563);
        let cert1565 := (@Arith.Scl.Pack.Slots.cons (nat_lit 33968) (nat_lit
          142147099612628447560094249451420156625876675290249863584215577137507602558395889014957162464369) cert203
          cert1564);
        let cert1687 := (@Arith.Scl.Pack.Env.mk (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565);
        let cert1688 := (@Arith.Scl.Pack.full (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565);
        let cert1689 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 142147099612628447560094249451420156625876675290249863584215577137507602558395889014957162464369)
          cert203 cert1564 cert1688);
        let cert1690 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 4184612429351127426774242675716687468747289448916655291124718924239971814254051900702321601) cert205
          cert1563 cert1689);
        let cert1691 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 123189155681684106884931634010912522262865832050300429542368598552797309731050425408529) cert207
          cert1562 cert1690);
        let cert1692 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 3626516991424066262914175689920590016275599283178793298076734627242406598105638241) cert208 cert1561
          cert1691);
        let cert1693 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 106759604092674681707267676114121405289399136953657549473835986553693267335089) cert222 cert1560
          cert1692);
        let cert1695 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 3142853898927689414091309020404527813282673524497558052160381128490484481) cert1516 cert1559 cert1693);
        let cert1696 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 92521236978647867587839177497263028446014705304764875391103097780049) cert223 cert1558 cert1695);
        let cert1697 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2723696222398300438277228575974065425712111198585912902679004321) cert209 cert1557 cert1696);
        let cert1698 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 80181819376440296690430350495277029812832617933583941319409) cert224 cert1556 cert1697);
        let cert1699 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2360440971957970405087884556368366151868839763713501761) cert225 cert1555 cert1698);
        let cert1700 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 69488091258440648976651787110847129790951743169169) cert212 cert1554 cert1699);
        let cert1701 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2045632525492085400708051079244226494478840801) cert214 cert1553 cert1700);
        let cert1702 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 60220569504315269825666080227390458785329) cert215 cert1552 cert1701);
        let cert1703 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1772809605944104030900705944460845441) cert227 cert1551 cert1702);
        let cert1704 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 52189043125911979478368687463889) cert229 cert1550 cert1703);
        let cert1705 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1536372667017338734680699681) cert231 cert1549 cert1704);
        let cert1706 := (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 45228669287213009940849) cert232 cert1548 cert1705);
        let cert1709 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 45228669287213009940849) cert232 cert1548 cert1705);
        let cert1712 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1331468965445347521) cert218 cert1547 cert1709);
        let cert1713 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 39196589992209) cert220 cert1546 cert1712);
        let cert1714 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1153892961) cert221 cert1545 cert1713);
        let cert1715 := (@Arith.Scl.Pack.tail (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 33969) cert248 cert1544 cert1714);
        let cert1727 := (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 92521236978647867587839177497263028446014705304764875391103097780049) cert223 cert1558 cert1695);
        let cert1734 := (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 45228669287213009940849) cert232 cert1548 cert1705);
        let cert1858 := (@Arith.Scl.RealTerm.add cert210 cert217);
        let cert1869 := (((((((cert1018).2).2).2).2).2).2).1;
        let cert1875 := (@Arith.Scl.RealTerm.le cert216 (@Arith.Scl.RealTerm.zero));
        let cert1888 := (@Arith.Scl.RealTerm.add cert211 cert1517);
        let cert1897 := (@Arith.Scl.Pack.Slots.nil (nat_lit 24));
        let cert1898 := (@Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) cert114 cert1897);
        let cert1899 := (@Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 25) cert113 cert1898);
        let cert1900 := (@Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 625) cert66 cert1899);
        let cert1912 := (@Arith.Scl.RealTerm.scale (nat_lit 2) cert113);
        let cert1915 := (@Arith.Scl.Pack.full (nat_lit 24) (nat_lit 15625) cert1900);
        let cert1916 := (@Arith.Scl.Pack.tail (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 625) cert66 cert1899 cert1915);
        let cert1917 := (@Arith.Scl.Pack.tail (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 25) cert113 cert1898 cert1916);
        let cert1918 := (@Arith.Scl.Pack.atomP (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 1) cert114 cert1897 cert1917);
        let cert1919 := (@Arith.Scl.Pack.Env.mk (nat_lit 24) (nat_lit 15625) cert1900);
        let cert1945 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert155);
        let cert1946 := (@_root_.HMul.hMul ℝ ℝ ℝ cert42 cert151 cert1945);
        let cert1947 := (@Arith.Scl.RealTerm.scale (nat_lit 4) cert1946);
        let cert1969 := (@Arith.Scl.Rules.L true cert1945);
        let cert1970 := (@Arith.Scl.Rules.L true cert151);
        let cert1971 := (@Arith.Scl.Rules.L true cert1946);
        let cert1972 := (@Arith.Scl.Rules.L true cert155);
        let cert1973 := (@Arith.Scl.Pack.Slots.nil (nat_lit 41904));
        let cert1974 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 1) (1 : ℝ) cert1973);
        let cert1975 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 41905) cert248 cert1974);
        let cert1976 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 1756029025) cert232 cert1975);
        let cert1977 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 73586396292625) cert231 cert1976);
        let cert1978 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 3083637936642450625) cert229 cert1977);
        let cert1979 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 129219847735001893440625) cert217 cert1978);
        let cert1980 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 5414957719335254344629390625) cert227
          cert1979);
        let cert1981 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 226913803228743833311694614140625) cert215
          cert1980);
        let cert1982 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 9508822924300510334926562805562890625)
          cert1972 cert1981);
        let cert1983 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit 398467224642812885585097614367112931640625)
          cert212 cert1982);
        let cert1984 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          16697769048657073970443515530053867400400390625) cert224 cert1983);
        let cert1985 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          699720011983974684731435518286907313413778369140625) cert223 cert1984);
        let cert1986 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          29321767102188459163670805393812850968604382558837890625) cert222 cert1985);
        let cert1987 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          1228728650417207381253625100027727519839366651128101806640625) cert1971 cert1986);
        let cert1988 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          51489874095733075311433159816661921718868659515523106207275390625) cert208 cert1987);
        let cert1989 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          2157683173981694520925606562117217829629191176997995765615875244140625) cert207 cert1988);
        let cert1990 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          90417713405702908899387542985522013150611256272101012558133252105712890625) cert205 cert1989);
        let cert1991 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          3788954280265980397428834988808299961076364694082392931248573929489898681640625) cert1970 cert1990);
        let cert1992 := (@Arith.Scl.Pack.Slots.cons (nat_lit 41904) (nat_lit
          158776129114545908554255330206011809868905062505522675783971490515274204254150390625) cert1969 cert1991);
        let cert2099 := (@Arith.Scl.Pack.Env.mk (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992);
        let cert2100 := (@Arith.Scl.Pack.full (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992);
        let cert2101 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          158776129114545908554255330206011809868905062505522675783971490515274204254150390625) cert1969 cert1991 cert2100);
        let cert2102 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          3788954280265980397428834988808299961076364694082392931248573929489898681640625) cert1970 cert1990 cert2101);
        let cert2103 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          90417713405702908899387542985522013150611256272101012558133252105712890625) cert205 cert1989 cert2102);
        let cert2104 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          2157683173981694520925606562117217829629191176997995765615875244140625) cert207 cert1988 cert2103);
        let cert2105 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          51489874095733075311433159816661921718868659515523106207275390625) cert208 cert1987 cert2104);
        let cert2106 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          1228728650417207381253625100027727519839366651128101806640625) cert1971 cert1986 cert2105);
        let cert2107 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          29321767102188459163670805393812850968604382558837890625) cert222 cert1985 cert2106);
        let cert2108 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          699720011983974684731435518286907313413778369140625) cert223 cert1984 cert2107);
        let cert2109 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          16697769048657073970443515530053867400400390625) cert224 cert1983 cert2108);
        let cert2110 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          398467224642812885585097614367112931640625) cert212 cert1982 cert2109);
        let cert2111 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          9508822924300510334926562805562890625) cert1972 cert1981 cert2110);
        let cert2112 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          226913803228743833311694614140625) cert215 cert1980 cert2111);
        let cert2113 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          5414957719335254344629390625) cert227 cert1979 cert2112);
        let cert2119 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          129219847735001893440625) cert217 cert1978 cert2113);
        let cert2120 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          3083637936642450625) cert229 cert1977 cert2119);
        let cert2121 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          73586396292625) cert231 cert1976 cert2120);
        let cert2122 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          1756029025) cert232 cert1975 cert2121);
        let cert2123 := (@Arith.Scl.Pack.tail (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          41905) cert248 cert1974 cert2122);
        let cert2129 := (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          1756029025) cert232 cert1975 cert2121);
        let cert2151 := (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          699720011983974684731435518286907313413778369140625) cert223 cert1984 cert2107);
        let cert2157 := (@Arith.Scl.Pack.atomM (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          1756029025) cert232 cert1975 cert2121);
        let cert2221 := (@Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468));
        let cert2222 := (@Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) (nat_lit 1) (1 : ℝ) cert2221);
        let cert2223 := (@Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) (nat_lit 73786976294838206469) (@S)
          cert2222);
        let cert2236 := (@Arith.Scl.Pack.full (nat_lit 73786976294838206468) (nat_lit
          5444517870735015416151863481856673447961) cert2223);
        let cert2237 := (@Arith.Scl.Pack.tail (nat_lit 73786976294838206468) (nat_lit
          5444517870735015416151863481856673447961) cert2223 (nat_lit 73786976294838206469) (@S) cert2222 cert2236);
        let cert2238 := (@Arith.Scl.Pack.atomP (nat_lit 73786976294838206468) (nat_lit
          5444517870735015416151863481856673447961) cert2223 (nat_lit 1) (1 : ℝ) cert2221 cert2237);
        let cert2240 := (@Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) (nat_lit
          5444517870735015416151863481856673447961) cert2223);
        let cert2241 := (@Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ));
        let cert2247 := (@Arith.Scl.RealTerm.scale (nat_lit 64) cert232);
        let cert2248 := (@Arith.Scl.RealTerm.add cert237 cert2247);
        let cert2255 := (@Arith.Scl.Pack.Slots.nil (nat_lit 135948));
        let cert2256 := (@Arith.Scl.Pack.Slots.cons (nat_lit 135948) (nat_lit 1) (1 : ℝ) cert2255);
        let cert2257 := (@Arith.Scl.Pack.Slots.cons (nat_lit 135948) (nat_lit 135949) cert237 cert2256);
        let cert2258 := (@Arith.Scl.Pack.Slots.cons (nat_lit 135948) (nat_lit 18482130601) cert232 cert2257);
        let cert2259 := (@Arith.Scl.Pack.Slots.cons (nat_lit 135948) (nat_lit 2512627173075349) cert215 cert2258);
        let cert2288 := (@Arith.Scl.Pack.Env.mk (nat_lit 135948) (nat_lit 341589151552420621201) cert2259);
        let cert2289 := (@Arith.Scl.Pack.full (nat_lit 135948) (nat_lit 341589151552420621201) cert2259);
        let cert2290 := (@Arith.Scl.Pack.tail (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit
          2512627173075349) cert215 cert2258 cert2289);
        let cert2291 := (@Arith.Scl.Pack.tail (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit
          18482130601) cert232 cert2257 cert2290);
        let cert2304 := (@Arith.Scl.Pack.tail (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit 135949)
          cert237 cert2256 cert2291);
        let cert2305 := (@Arith.Scl.Pack.atomP (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit 1) (1 :
          ℝ) cert2255 cert2304);
        let cert2310 := (@Arith.Scl.RealTerm.scale (nat_lit 31875) (1 : ℝ));
        let cert2311 := (@Arith.Scl.RealTerm.scale (nat_lit 32) cert215);
        let cert2320 := (@Arith.Scl.Rules.L true cert908);
        let cert2321 := (@Arith.Scl.Pack.Slots.nil (nat_lit 127756));
        let cert2322 := (@Arith.Scl.Pack.Slots.cons (nat_lit 127756) (nat_lit 1) (1 : ℝ) cert2321);
        let cert2323 := (@Arith.Scl.Pack.Slots.cons (nat_lit 127756) (nat_lit 127757) cert2320 cert2322);
        let cert2324 := (@Arith.Scl.Pack.Slots.cons (nat_lit 127756) (nat_lit 16321851049) cert215 cert2323);
        let cert2339 := (@Arith.Scl.Pack.Env.mk (nat_lit 127756) (nat_lit 2085230724467093) cert2324);
        let cert2340 := (@Arith.Scl.Pack.full (nat_lit 127756) (nat_lit 2085230724467093) cert2324);
        let cert2341 := (@Arith.Scl.Pack.tail (nat_lit 127756) (nat_lit 2085230724467093) cert2324 (nat_lit 16321851049)
          cert215 cert2323 cert2340);
        let cert2342 := (@Arith.Scl.Pack.tail (nat_lit 127756) (nat_lit 2085230724467093) cert2324 (nat_lit 127757)
          cert2320 cert2322 cert2341);
        let cert2347 := (@Arith.Scl.RealTerm.scale (nat_lit 32) cert2320);
        let cert2357 := (@Arith.Scl.Rules.L true cert907);
        let cert2358 := (@Arith.Scl.Pack.Slots.nil (nat_lit 127884));
        let cert2359 := (@Arith.Scl.Pack.Slots.cons (nat_lit 127884) (nat_lit 1) cert2320 cert2358);
        let cert2360 := (@Arith.Scl.Pack.Slots.cons (nat_lit 127884) (nat_lit 127885) (1 : ℝ) cert2359);
        let cert2361 := (@Arith.Scl.Pack.Slots.cons (nat_lit 127884) (nat_lit 16354573225) cert2357 cert2360);
        let cert2362 := (@Arith.Scl.Pack.Slots.cons (nat_lit 127884) (nat_lit 2091504596879125) cert225 cert2361);
        let cert2383 := (@Arith.Scl.Pack.Env.mk (nat_lit 127884) (nat_lit 267472065371886900625) cert2362);
        let cert2384 := (@Arith.Scl.Pack.full (nat_lit 127884) (nat_lit 267472065371886900625) cert2362);
        let cert2385 := (@Arith.Scl.Pack.tail (nat_lit 127884) (nat_lit 267472065371886900625) cert2362 (nat_lit
          2091504596879125) cert225 cert2361 cert2384);
        let cert2386 := (@Arith.Scl.Pack.tail (nat_lit 127884) (nat_lit 267472065371886900625) cert2362 (nat_lit
          16354573225) cert2357 cert2360 cert2385);
        let cert2389 := (@Arith.Scl.Pack.tail (nat_lit 127884) (nat_lit 267472065371886900625) cert2362 (nat_lit 127885) (1
          : ℝ) cert2359 cert2386);
        let cert2392 := (@Arith.Scl.RealTerm.scale (nat_lit 32) cert2357);
        let cert2401 := (@Arith.Scl.Pack.Slots.nil (nat_lit 561712));
        let cert2402 := (@Arith.Scl.Pack.Slots.cons (nat_lit 561712) (nat_lit 1) (1 : ℝ) cert2401);
        let cert2403 := (@Arith.Scl.Pack.Slots.cons (nat_lit 561712) (nat_lit 561713) cert2357 cert2402);
        let cert2404 := (@Arith.Scl.Pack.Slots.cons (nat_lit 561712) (nat_lit 315521494369) cert223 cert2403);
        let cert2427 := (@Arith.Scl.Pack.Env.mk (nat_lit 561712) (nat_lit 177232525166494097) cert2404);
        let cert2428 := (@Arith.Scl.Pack.full (nat_lit 561712) (nat_lit 177232525166494097) cert2404);
        let cert2429 := (@Arith.Scl.Pack.tail (nat_lit 561712) (nat_lit 177232525166494097) cert2404 (nat_lit 315521494369)
          cert223 cert2403 cert2428);
        let cert2430 := (@Arith.Scl.Pack.tail (nat_lit 561712) (nat_lit 177232525166494097) cert2404 (nat_lit 561713)
          cert2357 cert2402 cert2429);
        let cert2435 := (@Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ));
        let cert2436 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert223);
        let cert2445 := (@Arith.Scl.Pack.Slots.nil (nat_lit 6124));
        let cert2446 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 1) (1 : ℝ) cert2445);
        let cert2447 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 6125) cert248 cert2446);
        let cert2448 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 37515625) cert223 cert2447);
        let cert2463 := (@Arith.Scl.Pack.Env.mk (nat_lit 6124) (nat_lit 229783203125) cert2448);
        let cert2464 := (@Arith.Scl.Pack.full (nat_lit 6124) (nat_lit 229783203125) cert2448);
        let cert2465 := (@Arith.Scl.Pack.tail (nat_lit 6124) (nat_lit 229783203125) cert2448 (nat_lit 37515625) cert223
          cert2447 cert2464);
        let cert2466 := (@Arith.Scl.Pack.tail (nat_lit 6124) (nat_lit 229783203125) cert2448 (nat_lit 6125) cert248
          cert2446 cert2465);
        let cert2471 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert248);
        let cert2476 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 1) cert248 cert2445);
        let cert2477 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 6125) (1 : ℝ) cert2476);
        let cert2478 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 37515625) cert231 cert2477);
        let cert2487 := (@Arith.Scl.Pack.Env.mk (nat_lit 6124) (nat_lit 229783203125) cert2478);
        let cert2488 := (@Arith.Scl.Pack.full (nat_lit 6124) (nat_lit 229783203125) cert2478);
        let cert2489 := (@Arith.Scl.Pack.tail (nat_lit 6124) (nat_lit 229783203125) cert2478 (nat_lit 37515625) cert231
          cert2477 cert2488);
        let cert2492 := (@Arith.Scl.Pack.tail (nat_lit 6124) (nat_lit 229783203125) cert2478 (nat_lit 6125) (1 : ℝ)
          cert2476 cert2489);
        let cert2495 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert231);
        let cert2505 := (@Arith.Scl.Pack.Slots.nil (nat_lit 7660));
        let cert2506 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 1) (1 : ℝ) cert2505);
        let cert2507 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 7661) cert231 cert2506);
        let cert2508 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 58690921) cert229 cert2507);
        let cert2509 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 449631145781) cert205 cert2508);
        let cert2534 := (@Arith.Scl.Pack.Env.mk (nat_lit 7660) (nat_lit 3444624207828241) cert2509);
        let cert2535 := (@Arith.Scl.Pack.full (nat_lit 7660) (nat_lit 3444624207828241) cert2509);
        let cert2536 := (@Arith.Scl.Pack.tail (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit 449631145781)
          cert205 cert2508 cert2535);
        let cert2537 := (@Arith.Scl.Pack.tail (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit 58690921) cert229
          cert2507 cert2536);
        let cert2538 := (@Arith.Scl.Pack.tail (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit 7661) cert231
          cert2506 cert2537);
        let cert2543 := (@Arith.Scl.Pack.atomM (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit 1) (1 : ℝ)
          cert2505 cert2538);
        let cert2548 := (@Arith.Scl.RealTerm.scale (nat_lit 891) (1 : ℝ));
        let cert2549 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert229);
        let cert2557 := (@Arith.Scl.Pack.Slots.nil (nat_lit 5612));
        let cert2558 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 1) (1 : ℝ) cert2557);
        let cert2559 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 5613) cert229 cert2558);
        let cert2560 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 31505769) cert227 cert2559);
        let cert2578 := (@Arith.Scl.Pack.Env.mk (nat_lit 5612) (nat_lit 176841881397) cert2560);
        let cert2579 := (@Arith.Scl.Pack.full (nat_lit 5612) (nat_lit 176841881397) cert2560);
        let cert2580 := (@Arith.Scl.Pack.tail (nat_lit 5612) (nat_lit 176841881397) cert2560 (nat_lit 31505769) cert227
          cert2559 cert2579);
        let cert2581 := (@Arith.Scl.Pack.tail (nat_lit 5612) (nat_lit 176841881397) cert2560 (nat_lit 5613) cert229
          cert2558 cert2580);
        let cert2586 := (@Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ));
        let cert2587 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert227);
        let cert2596 := (@Arith.Scl.Pack.Slots.nil (nat_lit 5776));
        let cert2597 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) (1 : ℝ) cert2596);
        let cert2598 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 5777) cert232 cert2597);
        let cert2599 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 33373729) cert227 cert2598);
        let cert2614 := (@Arith.Scl.Pack.Env.mk (nat_lit 5776) (nat_lit 192800032433) cert2599);
        let cert2615 := (@Arith.Scl.Pack.full (nat_lit 5776) (nat_lit 192800032433) cert2599);
        let cert2616 := (@Arith.Scl.Pack.tail (nat_lit 5776) (nat_lit 192800032433) cert2599 (nat_lit 33373729) cert227
          cert2598 cert2615);
        let cert2617 := (@Arith.Scl.Pack.tail (nat_lit 5776) (nat_lit 192800032433) cert2599 (nat_lit 5777) cert232
          cert2597 cert2616);
        let cert2669 := (@Arith.Scl.RealTerm.scale (nat_lit 100) cert223);
        let cert2685 := (@Arith.Scl.RealTerm.add cert2357 cert225);
        let cert2701 := ((((((((((((cert909).2).2).2).2).2).2).2).2).2).2).1 cert915);
        let cert2710 := (@Arith.Scl.liftLe true cert908 (@S) (@hs) cert915);
        let cert2750 := (@Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) cert1946 cert538);
        let cert2751 := (@Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 21) cert165 cert2750);
        let cert2760 := (@Arith.Scl.Pack.Env.mk (nat_lit 20) (nat_lit 441) cert2751);
        let cert2762 := (@Arith.Scl.Pack.full (nat_lit 20) (nat_lit 441) cert2751);
        let cert2763 := (@Arith.Scl.Pack.tail (nat_lit 20) (nat_lit 441) cert2751 (nat_lit 21) cert165 cert2750 cert2762);
        let cert2817 := (@Arith.Scl.Rules.L true cert120);
        let cert2818 := (@Arith.Scl.Pack.Slots.nil (nat_lit 2987440));
        let cert2819 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit 1) (1 : ℝ) cert2818);
        let cert2820 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit 2987441) cert248 cert2819);
        let cert2821 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit 8924803728481) cert237 cert2820);
        let cert2822 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit 26662324575417007121) cert232 cert2821);
        let cert2823 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit 79652121591908359170567361) cert231
          cert2822);
        let cert2824 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit 237956013780652300428878927513201) cert229
          cert2823);
        let cert2825 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit 710879551764885689045550492088964708641)
          cert227 cert2824);
        let cert2826 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          2123710719004041867767928407636748818147177681) cert217 cert2825);
        let cert2827 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          6344460474092153841486487810038736526034422638504321) cert215 cert2826);
        let cert2828 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          18953701343182338164364234629709933086072801601595987232561) cert2817 cert2827);
        let cert2829 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          56623064494377987508086453466415272208590416489473517694029266401) cert212 cert2828);
        let cert2830 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          169158064416149069379145302630161107222103562427729255173368485646269841) cert2320 cert2829);
        let cert2831 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          505349737117444791975103222034751128320708288642657913804383122127578020066881) cert211 cert2830);
        let cert2832 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          1509702524003876386782894344738718945541545090530910600673680118751933807846623041521) cert2357 cert2831);
        let cert2833 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          4510147218012664476807076664140583265387579006800754095787179607644395886847123385784537761) cert210 cert2832);
        let cert2834 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          13473798715126972377257009916596808210932734415655851616672547634240781692598457134751545273259601) cert225
          cert2833);
        let cert2835 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          40252178707317637485685058962247885318477099035441333009563852376983915100518027381099291162691935671041) cert224
          cert2834);
        let cert2836 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          120251009009567710247872458231236784763716543219537891327424444708949204311806676237418647490363558993030396081)
          cert223 cert2835);
        let cert2837 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          359242794606551969870614344490784251511302113592319497605092210525747919878468048665390201677259201041697719498618721)
          cert222 cert2836);
        let cert2838 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          1073216653562192223422237987919892995119175897532352552244854278505250891509650465772981969488912904819210476836673010482961)
          cert208 cert2837);
        let cert2839 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          3206171432734489098132754076869393049231825962499948841030919710632005228582481697119303027911927457286006966131427255110227492801)
          cert207 cert2838);
        let cert2840 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          9578247991179754845814812972156776440390175385236809665598251811250188332081677703723787757008236474921965936906637170433753131320912241)
          cert206 cert2839);
        let cert2841 := (@Arith.Scl.Pack.Slots.cons (nat_lit 2987440) (nat_lit
          28614450757018037996335850680353012365855665943047239904204506989253073880982419320890296220584442982877352840518301055077781888386477386165281)
          cert205 cert2840);
        let cert2978 := (@Arith.Scl.Pack.Env.mk (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841);
        let cert2979 := (@Arith.Scl.Pack.full (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841);
        let cert2980 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          28614450757018037996335850680353012365855665943047239904204506989253073880982419320890296220584442982877352840518301055077781888386477386165281)
          cert205 cert2840 cert2979);
        let cert2981 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          9578247991179754845814812972156776440390175385236809665598251811250188332081677703723787757008236474921965936906637170433753131320912241)
          cert206 cert2839 cert2980);
        let cert2982 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          3206171432734489098132754076869393049231825962499948841030919710632005228582481697119303027911927457286006966131427255110227492801)
          cert207 cert2838 cert2981);
        let cert2983 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          1073216653562192223422237987919892995119175897532352552244854278505250891509650465772981969488912904819210476836673010482961)
          cert208 cert2837 cert2982);
        let cert2984 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          359242794606551969870614344490784251511302113592319497605092210525747919878468048665390201677259201041697719498618721)
          cert222 cert2836 cert2983);
        let cert2985 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          120251009009567710247872458231236784763716543219537891327424444708949204311806676237418647490363558993030396081)
          cert223 cert2835 cert2984);
        let cert2986 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          40252178707317637485685058962247885318477099035441333009563852376983915100518027381099291162691935671041) cert224
          cert2834 cert2985);
        let cert2987 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          13473798715126972377257009916596808210932734415655851616672547634240781692598457134751545273259601) cert225
          cert2833 cert2986);
        let cert2988 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 4510147218012664476807076664140583265387579006800754095787179607644395886847123385784537761)
          cert210 cert2832 cert2987);
        let cert2989 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 1509702524003876386782894344738718945541545090530910600673680118751933807846623041521) cert2357
          cert2831 cert2988);
        let cert2990 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 505349737117444791975103222034751128320708288642657913804383122127578020066881) cert211
          cert2830 cert2989);
        let cert2991 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 169158064416149069379145302630161107222103562427729255173368485646269841) cert2320 cert2829
          cert2990);
        let cert2992 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 56623064494377987508086453466415272208590416489473517694029266401) cert212 cert2828 cert2991);
        let cert2993 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 18953701343182338164364234629709933086072801601595987232561) cert2817 cert2827 cert2992);
        let cert2994 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 6344460474092153841486487810038736526034422638504321) cert215 cert2826 cert2993);
        let cert2999 := (@Arith.Scl.Pack.zeroM cert2978);
        let cert3000 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 2123710719004041867767928407636748818147177681) cert217 cert2825 cert2994);
        let cert3001 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 710879551764885689045550492088964708641) cert227 cert2824 cert3000);
        let cert3002 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 237956013780652300428878927513201) cert229 cert2823 cert3001);
        let cert3003 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 79652121591908359170567361) cert231 cert2822 cert3002);
        let cert3004 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 26662324575417007121) cert232 cert2821 cert3003);
        let cert3005 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 8924803728481) cert237 cert2820 cert3004);
        let cert3006 := (@Arith.Scl.Pack.tail (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 2987441) cert248 cert2819 cert3005);
        let cert3015 := (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 26662324575417007121) cert232 cert2821 cert3003);
        let cert3032 := (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          120251009009567710247872458231236784763716543219537891327424444708949204311806676237418647490363558993030396081)
          cert223 cert2835 cert2984);
        let cert3037 := (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 26662324575417007121) cert232 cert2821 cert3003);
        let cert3038 := (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          28614450757018037996335850680353012365855665943047239904204506989253073880982419320890296220584442982877352840518301055077781888386477386165281)
          cert205 cert2840 cert2979);
        let cert3117 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4));
        let cert3118 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) cert120 cert3117);
        let cert3121 := (@Arith.Scl.RealTerm.neg cert120);
        let cert3123 := (@Arith.Scl.Pack.Env.mk (nat_lit 4) (nat_lit 5) cert3118);
        let cert3124 := (@Arith.Scl.Pack.zeroP cert3123);
        let cert3125 := (@Arith.Scl.Pack.full (nat_lit 4) (nat_lit 5) cert3118);
        let cert3131 := (@Arith.Scl.Pack.Slots.nil (nat_lit 8));
        let cert3132 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) cert120 cert3131);
        let cert3133 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 9) cert165 cert3132);
        let cert3141 := (@Arith.Scl.Pack.full (nat_lit 8) (nat_lit 81) cert3133);
        let cert3142 := (@Arith.Scl.Pack.tail (nat_lit 8) (nat_lit 81) cert3133 (nat_lit 9) cert165 cert3132 cert3141);
        let cert3144 := (@Arith.Scl.Pack.Env.mk (nat_lit 8) (nat_lit 81) cert3133);
        let cert3145 := (@Arith.Scl.Pack.zeroM cert3144);
        let cert3148 := (@Arith.Scl.RealTerm.neg cert165);
        let cert3152 := (@Arith.Scl.Rules.neg_rule cert119);
        let cert3167 := (@Arith.Scl.Pack.Slots.nil (nat_lit 120));
        let cert3168 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 1) cert120 cert3167);
        let cert3169 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 121) cert113 cert3168);
        let cert3170 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 14641) cert1946 cert3169);
        let cert3171 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 1771561) cert115 cert3170);
        let cert3172 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 214358881) cert121 cert3171);
        let cert3173 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 25937424601) cert165 cert3172);
        let cert3174 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 3138428376721) cert157 cert3173);
        let cert3175 := (@Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 379749833583241) cert122 cert3174);
        let cert3216 := (@Arith.Scl.Pack.full (nat_lit 120) (nat_lit 45949729863572161) cert3175);
        let cert3217 := (@Arith.Scl.Pack.tail (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 379749833583241)
          cert122 cert3174 cert3216);
        let cert3218 := (@Arith.Scl.Pack.tail (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 3138428376721)
          cert157 cert3173 cert3217);
        let cert3219 := (@Arith.Scl.Pack.tail (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 25937424601)
          cert165 cert3172 cert3218);
        let cert3220 := (@Arith.Scl.Pack.tail (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 214358881)
          cert121 cert3171 cert3219);
        let cert3221 := (@Arith.Scl.Pack.tail (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 1771561) cert115
          cert3170 cert3220);
        let cert3222 := (@Arith.Scl.Pack.tail (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 14641) cert1946
          cert3169 cert3221);
        let cert3223 := (@Arith.Scl.Pack.tail (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 121) cert113
          cert3168 cert3222);
        let cert3224 := (@Arith.Scl.Pack.atomM (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 1) cert120
          cert3167 cert3223);
        let cert3225 := (@Arith.Scl.Pack.Env.mk (nat_lit 120) (nat_lit 45949729863572161) cert3175);
        let cert3235 := (@Arith.Scl.RealTerm.neg cert1946);
        let cert3239 := (@Arith.Scl.Rules.neg_rule cert156);
        let cert3242 := (@Arith.Scl.RealTerm.add cert115 cert121);
        let cert3247 := (@Arith.Scl.Rules.add_rule cert115 cert121);
        let cert3252 := (@Arith.Scl.RealTerm.add cert120 cert113);
        let cert3257 := (@Arith.Scl.Rules.add_rule cert120 cert113);
        let cert3266 := (@Arith.Scl.Pack.atomP (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 25937424601)
          cert165 cert3172 cert3218);
        let cert3304 := (@Arith.Scl.Rules.L true cert1102);
        let cert3305 := (@Arith.Scl.Pack.Slots.nil (nat_lit 1558323212));
        let cert3306 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit 1) (1 : ℝ) cert3305);
        let cert3307 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit 1558323213) cert248 cert3306);
        let cert3308 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit 2428371236174643369) cert237 cert3307);
        let cert3309 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit 3784187267112452083909224597) cert232
          cert3308);
        let cert3310 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit 5896986860680365563705968474335670161)
          cert231 cert3309);
        let cert3311 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          9189411511754210631248840980203469565797747293) cert113 cert3310);
        let cert3312 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          14320073272576008777166452078796740087521660469789812409) cert229 cert3311);
        let cert3313 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          22315302592516070784350226639241065187112655150377949907860150117) cert227 cert3312);
        let cert3314 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          34774454035036873178804075293740328583923838966897965064769683084985765921) cert215 cert3313);
        let cert3315 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          54189838942199474785467490109235347626575936886191037562893645649986770809278624173) cert212 cert3314);
        let cert3316 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          84445283932360806834602184894069347886617738156974432986812115466570858095009675833488827849) cert2320 cert3315);
        let cert3317 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          131593046180173767181769636340946210843488913427569096770862242401193693678782537310930763213257558837) cert2357
          cert3316);
        let cert3318 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          205064498531945761773009214728664862741801083702328317659477974359012991768858193470662006951025723283410383281)
          cert225 cert3317);
        let cert3319 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          319556768224535502627848296174579952108007454161894199556002356905868740841989653390577639908950738752652978072009401853)
          cert223 cert3318);
        let cert3320 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          497972729795554469887598500171347039894336298997513191218172766249126114785153641984361291748873142671757801063192236461775113689)
          cert222 cert3319);
        let cert3321 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          776002464281389274631754243640994569746181321956333435148986369090436165634207428075721583910934384817661020910608541959769146847282762757)
          cert208 cert3320);
        let cert3322 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          1209262653434892270547894664777019476442421872111580964360695572374212373202498302027424865933536376381235941250279688891992773653326495179004978241)
          cert207 cert3321);
        let cert3323 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          1884422063461566809349060484400882919093332661250393942892197615257056663753272253642421131197642650494784904880215081942810589012233492105376047835510208333)
          cert205 cert3322);
        let cert3324 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          2936538644581518692358986372582920250518341199557554486603507900438314361183059857559808650267005033144869252716836146624178879319966191723859737436273963343779933929)
          cert1102 cert3323);
        let cert3325 := (@Arith.Scl.Pack.Slots.cons (nat_lit 1558323212) (nat_lit
          4576076335722937249096414193546631393710506373524802485986543888481918143622828318403923355549272591137484148358609083201929534708628970938499114803030825306123370205166993877)
          cert3304 cert3324);
        let cert3451 := (@Arith.Scl.Pack.Env.mk (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325);
        let cert3453 := (@Arith.Scl.Pack.full (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325);
        let cert3454 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          4576076335722937249096414193546631393710506373524802485986543888481918143622828318403923355549272591137484148358609083201929534708628970938499114803030825306123370205166993877)
          cert3304 cert3324 cert3453);
        let cert3455 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          2936538644581518692358986372582920250518341199557554486603507900438314361183059857559808650267005033144869252716836146624178879319966191723859737436273963343779933929)
          cert1102 cert3323 cert3454);
        let cert3456 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          1884422063461566809349060484400882919093332661250393942892197615257056663753272253642421131197642650494784904880215081942810589012233492105376047835510208333)
          cert205 cert3322 cert3455);
        let cert3457 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          1209262653434892270547894664777019476442421872111580964360695572374212373202498302027424865933536376381235941250279688891992773653326495179004978241)
          cert207 cert3321 cert3456);
        let cert3458 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          776002464281389274631754243640994569746181321956333435148986369090436165634207428075721583910934384817661020910608541959769146847282762757)
          cert208 cert3320 cert3457);
        let cert3459 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          497972729795554469887598500171347039894336298997513191218172766249126114785153641984361291748873142671757801063192236461775113689)
          cert222 cert3319 cert3458);
        let cert3460 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          319556768224535502627848296174579952108007454161894199556002356905868740841989653390577639908950738752652978072009401853)
          cert223 cert3318 cert3459);
        let cert3461 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          205064498531945761773009214728664862741801083702328317659477974359012991768858193470662006951025723283410383281)
          cert225 cert3317 cert3460);
        let cert3462 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          131593046180173767181769636340946210843488913427569096770862242401193693678782537310930763213257558837) cert2357
          cert3316 cert3461);
        let cert3463 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 84445283932360806834602184894069347886617738156974432986812115466570858095009675833488827849)
          cert2320 cert3315 cert3462);
        let cert3464 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 54189838942199474785467490109235347626575936886191037562893645649986770809278624173) cert212
          cert3314 cert3463);
        let cert3465 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 34774454035036873178804075293740328583923838966897965064769683084985765921) cert215 cert3313
          cert3464);
        let cert3466 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 22315302592516070784350226639241065187112655150377949907860150117) cert227 cert3312 cert3465);
        let cert3467 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 14320073272576008777166452078796740087521660469789812409) cert229 cert3311 cert3466);
        let cert3469 := (@Arith.Scl.Pack.zeroM cert3451);
        let cert3470 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 9189411511754210631248840980203469565797747293) cert113 cert3310 cert3467);
        let cert3471 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 5896986860680365563705968474335670161) cert231 cert3309 cert3470);
        let cert3472 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 3784187267112452083909224597) cert232 cert3308 cert3471);
        let cert3473 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 2428371236174643369) cert237 cert3307 cert3472);
        let cert3474 := (@Arith.Scl.Pack.tail (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 1558323213) cert248 cert3306 cert3473);
        let cert3475 := (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 1) (1 : ℝ) cert3305 cert3474);
        let cert3483 := (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 3784187267112452083909224597) cert232 cert3308 cert3471);
        let cert3491 := (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          319556768224535502627848296174579952108007454161894199556002356905868740841989653390577639908950738752652978072009401853)
          cert223 cert3318 cert3459);
        let cert3499 := (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 3784187267112452083909224597) cert232 cert3308 cert3471);
        let cert3537 := (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 2428371236174643369) cert237 cert3307 cert3472);
        let cert3600 := (@Arith.Scl.Pack.Slots.nil (nat_lit 160));
        let cert3601 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 1) cert120 cert3600);
        let cert3602 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 161) cert113 cert3601);
        let cert3603 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 25921) cert1946 cert3602);
        let cert3604 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 4173281) cert115 cert3603);
        let cert3605 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 671898241) cert121 cert3604);
        let cert3606 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 108175616801) cert165 cert3605);
        let cert3607 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 17416274304961) cert157 cert3606);
        let cert3608 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 2804020163098721) cert1102 cert3607);
        let cert3609 := (@Arith.Scl.Pack.Slots.cons (nat_lit 160) (nat_lit 451447246258894081) cert122 cert3608);
        let cert3656 := (@Arith.Scl.Pack.full (nat_lit 160) (nat_lit 72683006647681947041) cert3609);
        let cert3657 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit
          451447246258894081) cert122 cert3608 cert3656);
        let cert3658 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit
          2804020163098721) cert1102 cert3607 cert3657);
        let cert3659 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit
          17416274304961) cert157 cert3606 cert3658);
        let cert3660 := (@Arith.Scl.Pack.atomP (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 108175616801)
          cert165 cert3605 cert3659);
        let cert3661 := (@Arith.Scl.Pack.Env.mk (nat_lit 160) (nat_lit 72683006647681947041) cert3609);
        let cert3668 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 108175616801)
          cert165 cert3605 cert3659);
        let cert3669 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 671898241)
          cert121 cert3604 cert3668);
        let cert3670 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 4173281)
          cert115 cert3603 cert3669);
        let cert3684 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 25921)
          cert1946 cert3602 cert3670);
        let cert3685 := (@Arith.Scl.Pack.tail (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 161) cert113
          cert3601 cert3684);
        let cert3732 := (@Arith.Scl.RealTerm.le cert88 (@Arith.Scl.RealTerm.zero));
        (@_root_.Classical.byContradiction cert158 (@fun (xarg1 : (@_root_.Not cert158)) => let cert3232 :=
          (@Arith.Scl.Asym.realNLt cert122 cert157 (@xarg1));
        (@Arith.Scl.splitGuard cert165 cert168 (@fun (xarg2 : (@Arith.Scl.RealTerm.le cert165 cert168)) => let cert1089 :=
          (@Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 2) cert165 cert115 cert950 (@xarg2));
        let cert1844 := (@Arith.Scl.RealTerm.notLe cert114 cert1512 (@Arith.Scl.revLe (@Arith.Scl.RealTerm.le cert114
          cert1512) cert218 cert1518 (@Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1) cert114 cert66
          cert1068) (@Arith.Scl.Pack.concludeLT (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit
          162163528661282362689910374937918800383921838107570324161535191093655622206297893443538012981176699460848)
          cert1518 cert218 (nat_lit
          19314379306965502940675366241604019100625308545829299484773403572418656529722203096625987748509027574) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299906566690738058953601)
          (@Arith.Scl.Pack.addP cert1687 cert1516 cert1517 (nat_lit
          9657189653482751470337683122373436499776498979960304252588965692850665027109857960058540831994785603) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612345136567446916514241971)
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 3142853898927689414091309020404527813282673524497558052160381128490484481) cert1516 cert1559 cert1693)
          (@Arith.Scl.Pack.scaleP cert1687 cert232 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612345136567446916514241971) (nat_lit 1)
          cert1706)) (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1331468965445347521) cert218 cert1547 cert1709) (nat_lit 63) cert528 (@Arith.Scl.Pack.sum cert1687
          (nat_lit
          117141719594160158427522703710081742867840511062948436229084289852159710283802481106480567376923290119130)
          (nat_lit
          45021809067122204262387671227837057516081327044621887932450901241495911922495412337057445604253409341718) true
          false (@Arith.Scl.Pack.sum cert1687 (nat_lit
          70787200160028576161681180891743017021031200891451194268851877590800855317788821472294408771371349727386)
          (nat_lit
          46354519434131582265841522818338725846809310171497241960232412261358854966013659634186158605551940391744) true
          false (@Arith.Scl.Pack.sum cert1687 (nat_lit
          68314959608736983901168770385437141318404478868957272272472713560063971889479516197673760990866866658970)
          (nat_lit 2472240551291592260512410506305875702626722022493921996379164030736883428309305274620647780504483068416)
          true false (@Arith.Scl.Pack.sum cert1687 (nat_lit
          22771653202912327967056256795145713772801492956319090757490904520021323963159803182823860580863142048034)
          (nat_lit
          45543306405824655934112513590291427545602985912638181514981809040042647926319713014849900410003724610936) true
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898159703504301123) true
          (nat_lit 2357) (@Arith.Scl.Pack.ofLT cert1687 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898159703504301123)
          (@Arith.Scl.Pack.zeroM cert1687) (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1) (1 : ℝ) cert1543 cert1715) (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.mul cert1687 (nat_lit
          19314379306965502940675366238461165201697619131737990464368875759135983005224645044465606620018543092) false
          (nat_lit 2357) (@Arith.Scl.Pack.ofEqRev cert1687 (1 : ℝ) cert232 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898159703504301121) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612345136567446916514241971)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1) (1 : ℝ) cert1543 cert1715) cert1706 cert569))) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          1236120275645792188203223439261514572734331066197740161538944938090869259443484002429835520630448455808) (nat_lit
          1236120275645800072309187067044361129892390956296181834840219092646014168865821272190812259874034612608) false
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          19314379306965502940675366238461165198973922909339690024046014657669832178804437537966180009850757122) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEq cert1687 cert214 cert780 (nat_lit
          9657189653482751470337683119230582600848809565868995230138805354075906101904248828653933209025460321) (nat_lit
          9657189653482751470337683119230582598125113343470694793907209303593926076900188709312246800825296801)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2045632525492085400708051079244226494478840801) cert214 cert1553 cert1700) (@Arith.Scl.Pack.atomM
          (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2723696222398300438277228575974065425712111198585912902679004321) cert209 cert1557 cert1696)
          (cert784).1)) (@Arith.Scl.Pack.mul cert1687 (nat_lit
          19314379306965626129831047922568142654568608692127841169378423322593971388528457377981441560531790822) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert1687 cert788 cert207 (nat_lit
          9657189653482751470337683119230675122085788213736583071361935142596437517317604672773550806602081171) (nat_lit
          9657189653482874659493364803337467532482820478391258098016488179997533871210852705207890753929709651)
          (@Arith.Scl.Pack.negM cert1687 cert223 (nat_lit
          9657189653482751470337683119230675122085788213736583071361935142596437517317604672773550806602081171) cert1727)
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 123189155681684106884931634010912522262865832050300429542368598552797309731050425408529) cert207
          cert1562 cert1690) (cert793).1)))) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          19159873373137936471112273018348023617769478410008069683169026457440692805838793342623794905569132024384)
          (nat_lit
          27194646060993645794729249799990702229039831761489172277063385803918162160174866291562363699982808367360) false
          false (@Arith.Scl.Pack.sum cert1687 (nat_lit
          14833443310963288604180347134900793249854187469172694973403287846600219081828756276260672584730354940928)
          (nat_lit 4326430062174647866931925883447230367915290940835374709765738610840473724010037066363122320838777083456)
          false false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          19314379311150115370026493665235407877414306600485279913285531050260701929464526401381084094700982996) false
          (nat_lit 767) (@Arith.Scl.Pack.ofEqRev cert1687 cert232 cert205 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612254679228872490494360273) (nat_lit
          9657189657667363899688810546004825276565497034616284681101093170692710426852271722152211604206622723) cert1734
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 4184612429351127426774242675716687468747289448916655291124718924239971814254051900702321601) cert205
          cert1563 cert1689) cert573)) (@Arith.Scl.Pack.mul cert1687 (nat_lit
          67600469721478872920811341928862974498676420950552729840089665794382401937656829161923786263105891929) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert1687 cert804 cert203 (nat_lit
          57943137920896508822026098715382940477670985508008444358041643699237272927441970858136611602439126438) (nat_lit
          9657331800582364098785243213480034021005435442544285482048022095145129010214858303787174660666765491)
          (@Arith.Scl.Pack.scaleM cert1687 cert223 (nat_lit
          9657189653482751470337683119230490079611830918001407393006940616539545487906995143022768600406521073) (nat_lit 6)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 92521236978647867587839177497263028446014705304764875391103097780049) cert223 cert1558 cert1695))
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 142147099612628447560094249451420156625876675290249863584215577137507602558395889014957162464369)
          cert203 cert1564 cert1688) ((cert810).2).1))) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          4944481102583168752812893757046058291634590497724925558878432194338811648944186150087419052115951752192) (nat_lit
          22250164958410477041916356042944643937405241263764246718184953609579350511230680141474944647866856615168) false
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          19314379306965502940675366238461165201697619131737990464368875759135983003688227148778980672327936532) false
          (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert1687 cert231 cert248 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991501075927240880820968823601441) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898159703504335091)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1536372667017338734680699681) cert231 cert1549 cert1704) (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 33969) cert248 cert1544 cert1714) cert675)) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          12361202753244139536290568528852527354136060268314395600428089222263231629525716698052224814440390809344)
          (nat_lit 9888962205166337505625787514092116583269180995449851117756864387316118881704963443422719833426465805824)
          false false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          48285948254859920063635033315830184977093985423103107814172223524465748552834830851766503181407776599) false
          (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert1687 cert659 cert231 (nat_lit
          38628758601377168593297350196599602376245175857234112581987785644897757048686158276851004743222775796) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991504148672574915498438185000803)
          (@Arith.Scl.Pack.addM cert1687 cert658 cert229 (nat_lit
          28971568947894417122959667077369019775396366291365117349803347765329817735116984280932323408405938563) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567939313569173995918681334816837233)
          (@Arith.Scl.Pack.scaleM cert1687 cert205 (nat_lit
          9657189649298139040986555692456339925132122097121705783267782588443272578372328093644107802801979521) (nat_lit 3)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 4184612429351127426774242675716687468747289448916655291124718924239971814254051900702321601) cert205
          cert1563 cert1689)) (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 52189043125911979478368687463889) cert229 cert1550 cert1703)) (@Arith.Scl.Pack.atomP (nat_lit 33968)
          (nat_lit 4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561)
          cert1565 (nat_lit 1536372667017338734680699681) cert231 cert1549 cert1704) cert667)) (@Arith.Scl.Pack.mul
          cert1687 (nat_lit
          38628758613931005881350732476922330403395238263475980928737751512953589381660013450869999349322132054) false
          (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert1687 cert646 cert229 (nat_lit
          28971568960448254411013049357691747802546428697606985696553313633385545690004587630992361277130367043) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879568043691655425819877638072191765011)
          (@Arith.Scl.Pack.scaleM cert1687 cert227 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437877795181896668195876997453759043455681) (nat_lit 3)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1772809605944104030900705944460845441) cert227 cert1551 cert1702)) (@Arith.Scl.Pack.atomP (nat_lit
          33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 52189043125911979478368687463889) cert229 cert1550 cert1703) cert651)))))) (@Arith.Scl.Pack.sum cert1687
          (nat_lit
          35132846861955874640867854174142443499616352012704732941746306111959050903848569877474179018760920103062)
          (nat_lit 9888962205166329621519817053694614016464975031917154990704595129536861018646842459583266585492489238656)
          false false (@Arith.Scl.Pack.sum cert1687 (nat_lit
          29570314718964185002173985711084067609235721424544965887778188087933989938128411636035337486285407737814)
          (nat_lit 5562532142991689638693868463058375890380630588159767053968118024025060965720158241438841532475512365248)
          false false (@Arith.Scl.Pack.sum cert1687 (nat_lit
          24625833616381016249361091954037985632164464392965937842070316594259896109026356063383379595698182566870)
          (nat_lit 4944481102583168752812893757046081977071257031579028045707871493674093829102055572651957890587225170944)
          false false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          8208611205460338749787030651345995210721488130988645947356772198086632036342118687794459865232727522290) false
          (nat_lit 2) (@Arith.Scl.Pack.ofLE cert1687 cert628 cert629 (nat_lit
          5736370654168754373380583772822966064904192882126183167917556100463386952551679279461950259353650002162) (nat_lit
          2472240551291584376406446878523029145817295248862462779439216097623245083790439408332509605879077520128)
          (@Arith.Scl.Pack.scaleM cert1687 cert232 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612254679228872490494360273) (nat_lit
          594) cert1734) (@Arith.Scl.Pack.scaleP cert1687 cert227 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437881340801108556403938798865647965146563) (nat_lit
          256) (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1772809605944104030900705944460845441) cert227 cert1551 cert1702)) cert639)) (@Arith.Scl.Pack.mul
          cert1687 (nat_lit
          19314379306965502940675366238461257722934597779605578303546373022164429019929904580671710510106348324) false
          (nat_lit 255) (@Arith.Scl.Pack.ofLE cert1687 cert248 cert223 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898159703504267153) (nat_lit
          9657189653482751470337683119230675122085788213736583071361935142596437517317604672773550806602081171)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 33969) cert248 cert1544 cert1714) cert1727 cert714))) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          1854180413468688282304841991506939711901762203605203917877722231713208249795959391484063380667948742080) (nat_lit
          3708351729523001356389026471551436178478868384554563136090395792311852715924198849954778151807563623168) false
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          28971568960448254411013156117295932998465034431331311216839409870518878903061865491938490322936699095) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEq cert1687 cert224 cert727 (nat_lit
          9657189653482751470337683119230582600848729384049618791887747449217496225582487075280226119562981713) (nat_lit
          19314379306965502940675472998065350397616305047281692424951662421301382677479378416658264203373717382)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 80181819376440296690430350495277029812832617933583941319409) cert224 cert1556 cert1697)
          (@Arith.Scl.Pack.addP cert1687 cert223 cert222 (nat_lit
          9657189653482751470337683119230675122085788213736583071361935142596437517317604672773550806602081171) (nat_lit
          9657189653482751470337789878834675275530516833545109353589727278704945160161773743884713396771636211) cert1727
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 106759604092674681707267676114121405289399136953657549473835986553693267335089) cert222 cert1560
          cert1692)) cert749)) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          1854180413468688282304835158691129209831604445932511621657820586295019572271201321985335765099343363520) (nat_lit
          1854171316054313074084191312860306968647263938622051514432575206016833143652997527969442386708220259648) false
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          28971568960448254411013049354548893903618819467695494088403446660859680816737520656020871329677240055) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEq cert1687 cert1516 (@Arith.Scl.RealTerm.add cert224 cert225) (nat_lit
          9657189653482751470337683116087728701921120151777686211779910066285317978114741855737778575013816641) (nat_lit
          19314379306965502940675366238461165201697699315917807876623536594574362838622778800283092754663423414)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 3142853898927689414091309020404527813282673524497558052160381128490484481) cert1516 cert1559 cert1693)
          (@Arith.Scl.Pack.addP cert1687 cert224 cert225 (nat_lit
          9657189653482751470337683119230582600848889747688371672481128309918486779642112740516093287445620531) (nat_lit
          9657189653482751470337683119230582600848809568229436204142408284655876058980666059766999467217802883)
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 80181819376440296690430350495277029812832617933583941319409) cert224 cert1556 cert1697)
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2360440971957970405087884556368366151868839763713501761) cert225 cert1555 cert1698))
          ((((((((((((cert1009).2).2).2).2).2).2).2).2).2).2).1 cert1011))) (@Arith.Scl.Pack.mul cert1687 (nat_lit
          28971426813348641782565489263442296385113499040969554913008987594013017869578086374522537292315941557) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert1687 cert861 cert209 (nat_lit
          19314237159865890312227806144211713781540993252702259242547321138470960941253675268038464686132636114) (nat_lit
          9657189653482751470337683119230582603572505788267295670461666455542056928324411106484072606183305443)
          (@Arith.Scl.Pack.addM cert1687 cert225 cert203 (nat_lit
          9657189653482751470337683119230582600848809563508554260226467474480106946243933756029319939790799361) (nat_lit
          9657047506383138841890123024981131180692183689193704982320853663990853995009741512009144746341836753)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2360440971957970405087884556368366151868839763713501761) cert225 cert1555 cert1698)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 142147099612628447560094249451420156625876675290249863584215577137507602558395889014957162464369)
          cert203 cert1564 cert1688)) (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2723696222398300438277228575974065425712111198585912902679004321) cert209 cert1557 cert1696)
          cert883))))) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          3708360826937368680271609602550562842274858930737356032072699448352651501872863975378625677605476035328) (nat_lit
          6180601378228960941248207451144051174190116101179798958631895681184209516773978484204640907887013203328) false
          false (@Arith.Scl.Pack.sum cert1687 (nat_lit
          1854180413468688282304835158892271859362971436646847084710336408624996110324145694017209203127074386368) (nat_lit
          1854180413468680397966774443658290982911887494090508947362363039727655391548718281361416474478401648960) false
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          28971568960448254411013049357691747802546428697606985698599006384765564223814776469018893798860537287) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEq cert1687 cert220 cert886 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898120506914308913) (nat_lit
          19314379306965502940675366238461165201697619131737990466414568505197572721202476561120773291946228374)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 39196589992209) cert220 cert1546 cert1712) (@Arith.Scl.Pack.addP cert1687 cert215 cert214 (nat_lit
          9657189653482751470337683119230582600848809565868995232184498100137495817882125573978387093963086451) (nat_lit
          9657189653482751470337683119230582600848809565868995234230070405060076903320350987142386197983141923)
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 60220569504315269825666080227390458785329) cert215 cert1552 cert1701) (@Arith.Scl.Pack.atomP (nat_lit
          33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 2045632525492085400708051079244226494478840801) cert214 cert1553 cert1700)) cert923))
          (@Arith.Scl.Pack.mul cert1687 (nat_lit
          28971568960448131218230850682160796607998242095164202302536922495744615492948723146272132413725025765) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert1687 cert926 cert212 (nat_lit
          19314379306965379747893167562930214007149432529295137582261226175527647338549312391244181758477555474) (nat_lit
          9657189653482751470337683119230582600848809565869064720275696320216968154399410755027950655247470291)
          (@Arith.Scl.Pack.addM cert1687 cert208 cert207 (nat_lit
          9657189653482751466711166127806516337934633875948405215908838596389198204535565280655753105398662881) (nat_lit
          9657189653482628281182001435123697669214798653346732366352387579138449134013747110588428653078892593)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 3626516991424066262914175689920590016275599283178793298076734627242406598105638241) cert208 cert1561
          cert1691) (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 123189155681684106884931634010912522262865832050300429542368598552797309731050425408529) cert207
          cert1562 cert1690)) (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 69488091258440648976651787110847129790951743169169) cert212 cert1554 cert1699) cert951)))
          (@Arith.Scl.Pack.sum cert1687 (nat_lit
          1854180413468688282536925413728750169009849415670493541851108051339283829318037430327686695993114956096) (nat_lit
          4326420964760272658711282037415301005180266685509305416780787629844925687455941053876954211893898247232) false
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          28971568960448254414639459589511721390778897119851461591423563302176309833094334848870104624892421189) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert1687 cert957 cert208 (nat_lit
          19314379306965502940675259478857072527015911864061876342963526139429525032405300313729538323282481826) (nat_lit
          9657189653482751473964200110654648863762985255789585248460037162746784800689034535140566301609939363)
          (@Arith.Scl.Pack.addM cert1687 cert222 cert215 (nat_lit
          9657189653482751470337576359626489926167102298192881110779148480431037845062826071911606010236966033) (nat_lit
          9657189653482751470337683119230582600848809565868995232184377658998487187342474241817932313045515793)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 106759604092674681707267676114121405289399136953657549473835986553693267335089) cert222 cert1560
          cert1692) (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 60220569504315269825666080227390458785329) cert215 cert1552 cert1701)) (@Arith.Scl.Pack.atomP (nat_lit
          33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 3626516991424066262914175689920590016275599283178793298076734627242406598105638241) cert208 cert1561
          cert1691) cert973)) (@Arith.Scl.Pack.sum cert1687 (nat_lit
          1854180413468688282304835158892271859362971436646847084579412072877054368501561582401663185369238408640) (nat_lit
          2472240551291584376406446878523029145817295248862458332201375556967871318954379471475291026524659838592) false
          false (@Arith.Scl.Pack.mul cert1687 (nat_lit
          28971568960448254411013049357691747802546428697606985696553313638703974507836899725025987271394350135) false
          (nat_lit 63) (@Arith.Scl.Pack.ofEq cert1687 cert221 cert976 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898159702350408161) (nat_lit
          19314379306965502940675366238461165201697619131737990464368875759135983005224599817127827569043941974)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1153892961) cert221 cert1545 cert1713) (@Arith.Scl.Pack.addP cert1687 cert220 cert218 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898198900094293331) (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299909229628668949648643)
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 39196589992209) cert220 cert1546 cert1712) (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1331468965445347521) cert218 cert1547 cert1709)) cert1070)) (@Arith.Scl.Pack.mul cert1687 (nat_lit
          38628758613931005881350732476922330403395238263475911440646493077622989358662179241801422289447809978) false
          (nat_lit 63) (@Arith.Scl.Pack.ofLE cert1687 cert212 cert1083 (nat_lit
          9657189653482751470337683119230582600848809565868925744093179438919014850825189060768368751761131953) (nat_lit
          28971568960448254411013049357691747802546428697606985696553313638703974507836990181033053537686678025)
          (@Arith.Scl.Pack.atomM (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 69488091258440648976651787110847129790951743169169) cert212 cert1554 cert1699) (@Arith.Scl.Pack.addP
          cert1687 cert221 cert1082 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612299907898159704658194083) (nat_lit
          19314379306965502940675366238461165201697619131737990464368875759135983005224690273134893833028483942)
          (@Arith.Scl.Pack.atomP (nat_lit 33968) (nat_lit
          4828594826741375735168841559615291300424404782934497616092218939783995751306149953949079851752150561) cert1565
          (nat_lit 1153892961) cert221 cert1545 cert1713) (@Arith.Scl.Pack.scaleP cert1687 cert232 (nat_lit
          9657189653482751470337683119230582600848809565868995232184437879567991502612345136567446916514241971) (nat_lit 2)
          cert1706)) cert1089))))))))));
        let cert1851 := (@Arith.Scl.Pack.concludeLT (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          2354148391573762578880705722263122434507855623387307147112748727462253708073294835788366350797673353570559487625207524589225299503934951602143131596450415040970059733126602991990930172648260582215716)
          (@Arith.Scl.RealTerm.zero) cert1102 (nat_lit 0) (nat_lit
          110453122218224458702049671134221666107137339107270834058422744914985429354115449692364196805225039911708631187747352555738620943183080134177543051211956743429304715672398003744439315272830225)
          (@Arith.Scl.Pack.zeroP cert1317) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          1295573588502205711236594680606405912517970095995486840193817314215048337535359094430383911239883300935626723341246167632614347772008720203339401082022113782974447491281493717694804161)
          cert1102 cert1161 cert1319) (nat_lit 3) cert528 (@Arith.Scl.Pack.sum cert1317 (nat_lit
          1631696159482218258526770852657591335435560764242294366068804778658877237090645475866350844952308954681531331066530227380942464530389076218990788124625139319807250966010947967224297050271005551562380)
          (nat_lit
          722452232091544320353934869605531099072294859145012781043943948803376470982649359922015505845364398889028156558677297208282834973545875383152343471825275721162808767115655024766633122377255030653336)
          true true (@Arith.Scl.Pack.sum cert1317 (nat_lit
          965739153724247259867102637882467866531607211109870481493694431039995642761335755870700762432230565002301912634300031919307083718455391136234766638928100571343097396408204136167712845332263879581310)
          (nat_lit
          665957005757970998659668214775123468903953553132423884575110347618881594329309719995650082520078389679229418432230195461635380811933685082756021485697038748464153569602743831056584204938741671981070)
          true false (@Arith.Scl.Pack.sum cert1317 (nat_lit
          936783867395105101792507089393957265054640109144123395247622285991586532978277445338744995490745485222973622079330082423579147652139209352179430815561340097844606684203760425631047838972137912652288)
          (nat_lit
          28955286329142158074595548488510601476967101965747086246072145048409109783058310531955766941485079779328290554969949495727936066316181784055335823366760473498490712204443710536665006360125966929022)
          true false (@Arith.Scl.Pack.sum cert1317 (nat_lit
          230223188902231987286284114755375793905067303611574183039726551540703216163873678235679497533523988550722946905219001844032038037540520451115150187150631786195315050491549701248293569132154669812224)
          (nat_lit
          706560678492873114506222974638581471149572805532549212207895734450883316814403767103065497957221496672250675174111080579547109614598688901064280628410708311649291633712210724382754269839983242840064)
          true false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495025933032967634387)
          true (nat_lit 2084351) (@Arith.Scl.Pack.ofLT cert1317 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495025933032967634387)
          cert1321 cert1346 (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          14477311805200537643156161478107640196437541077023579184026037139380993205097435919512147228833736445341457727274886875969590208206920470519645897300555572897568325454639332724277261596144324444160)
          (nat_lit
          692083366687672576863066813160473830953135264455525633023869697311502323609306331183553350728387760226909217446836193703577519406391768430544634731110152738751723308257571391658477008243838918395904)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495027750103730349155)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofEqRev cert1317 (@Arith.Scl.RealTerm.zero) cert237 (nat_lit 0) (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495027750103730349155)
          cert1321 (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 1817070762714769) cert237 cert1139 cert1343) cert720)) (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138327574455446582471217902303183864246748151793969577151594855812372526509102715650902836997293768446532597304580200668)
          false (nat_lit 3132927) (@Arith.Scl.Pack.ofEqRev cert1317 (1 : ℝ) cert232 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495025933032967634385)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646922951506664271612566283)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 1) (1 : ℝ) cert1137 cert1345) cert1353 cert569)))) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          662718741082788283225532294224898080281259509751445580323457520784710515338463728125549466432251236140153810367265485513501803379998922230130331724332227610344603474633903212774965505784564862)
          (nat_lit
          28954623610401075286312322956216376578886820706237334800491821590888325072542972068227641392018647528092150401159582230242422564512801785133105693035036141270880367600969076633452231394620182364160)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          331359370541394141612766147112449040140629754875722790161728760392355257669231864062774733216125618070076905183632742756750901689999461115065165862166113805172301737316951606387482752892282431)
          false (nat_lit 1) (@Arith.Scl.Pack.ofEq cert1317 cert114 cert1058 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374056088137566202210923098153350621557829812762853643279969640740196155608609537)
          (nat_lit
          220906247027596094408510764741632693427086503250481860107819175283552514100068076835051441980516666918484973060258686668613335487788538016911815240608283992409448094036981965647286597283672894)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 19808847222373586504808032912632993528012688564855366875854285736877359024849) cert114 cert1147
          cert1335) (@Arith.Scl.Pack.addP cert1317 cert66 cert113 (nat_lit
          110453123513798047204255382370816346713543251625240930053909590174749770530904289607262746959722332113388483063296992337001885482212006846745760748687337045831629725464912018348358319092241019)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227788695020794334805096489996961694331611450005576531170166054491920946946577818368572069947298928278191431875)
          (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          5065947026961740502379539455724113380961796550939922916440017096906414578940559497494135979220380211226818066523322425286124606633)
          cert66 cert1154 cert1328) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          65403785185383653504557873587618434626661429779103263979791237369589121126399869925224452272995245223797489)
          cert113 cert1151 cert1331)) cert1064)) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          14477311805200537643156161478107640196437541076420308230449737496499709504772816385953942515212705965109322948726479011392021219529516950030362378991778419477342846829051768822081009582433301561344)
          (nat_lit
          14477311805200537643156161478108736382449279629817026570042084094388615567770155682273698876805941562982827452433103218850401344983284835102743314043257721793537520771917307811371221812186880802816)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408510764741632693427086503241276675879665183967585899425854742217314796679881377641438643626807846243164386284324904633031652511471228324544415997757747937348648217505390954)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEq cert1317 cert214 cert780 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802624725857955989738622193174486398762413460063451508161730349520248252603367772994877701264279191788057595923628747842219345)
          (nat_lit
          110453123513798047204255382370816346713543251616035745825755598858783274699996786227576174486706891242676230166744394735002655934804656380428284738476350623280136805969690341425019469663171609)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          118843305831237984669042434464752829518663310624388823058226277179653582895481556480124187139306858787899102304285125415041)
          cert214 cert1153 cert1329) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          9205184228153986250019468869167001000147116748902059908915701956629681161982132640992771525757978516075007202171281692677155153600913563304462777)
          cert209 cert1156 cert1326) (cert784).1)) (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408510764741649419898212884976456093903230042944162224850008479038600141552825036056256522406510974408728047866566235887187855744068263577171898205137898373586597012515058606)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEqRev cert1317 cert788 cert207 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575808329433869631213814187458741340709926698931757730385918770707)
          (nat_lit
          110453123513798047204255382370833073184669633351215163849320457835359481280844691810876850317216084904664590283136898511743259290757906453318224530254076118430557495211199441828866626596287899)
          (@Arith.Scl.Pack.negM cert1317 cert223 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575808329433869631213814187458741340709926698931757730385918770707)
          cert1368) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          16726471126381725974233795410872726556737711680904583153559081607133753072658159762822614758470714960478547131961275702718292979138996564353946802933593628653513)
          cert207 cert1158 cert1324) (cert793).1))))) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          267830931114956213472874475035838234481166914725024366814860563800628936299298780021367744853283791843575804396067212600356561359387859200507744616308193605887294174659898592634458625020018804781070)
          (nat_lit
          398126074643014785186793739739285234422786638407399517760249783818252658030010939974282337666794597835653614036162982861278819452545825882248276869388845142576859394942845238422125579918722867200000)
          false false (@Arith.Scl.Pack.sum cert1317 (nat_lit
          217159677078008064647343123080289473925808857366102597560856794605439553186630086604983919558639201091358339373019709367428764396248294114836673759987011926968328838928116782790973378357003725045760)
          (nat_lit
          50671254036948148825531351955548760555358057358921769254003769195189383112668693416383825294644590752217465023047503232927796963139565085671070856321181678918965335731781809843485246663015079735310)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408511477742807488938200741949567258260962722376952670477935879114770425983316244599770446139546416592843388261157525751583530436184704515552092324755978172598239520626834844)
          false (nat_lit 983039) (@Arith.Scl.Pack.ofEqRev cert1317 cert232 cert205 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646768038545201794322702489)
          (nat_lit
          110453123513798047204256095371991142224657490324326328207053137268149926908772091887047134747707293448178514016172340695858599685360097845397267181633346690100673826109210134053037726304132355)
          cert1376 (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          713001174795511114238699085398153143552159347183339608304659323843512098342296586581892798264798873811109562669939211003927081988864649255327462364639027104693336497969)
          cert205 cert1159 cert1323) cert573)) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          50670591318201883742894117600409589278555350475761945928039463790317955026950418240310317649327025933632902947366767656815919323060439401919073663443315752345926791565397881429454511080436942307328)
          (nat_lit
          662718746265082637234355139171276802706883159823325964305404871428085718275176073507645317564818584562075680735576111877640079125683751997192877865926573038544166383928414030735582578137427982)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          773171864596586360822969323736718586403737647640410551880484982152068405562597934575047571553451933801771590383404047497801503342597036772446802725880672490629986443563810446616432359015456273)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEqRev cert1317 cert804 cert203 (nat_lit
          662718741082788283225532294224898080281259509751445580323457510652816461414982723366339747413653706909551592740244455381908731454719158271017371771731169152968977724201952349764814080098988390)
          (nat_lit
          110453123513798077597437029511820506122478137888964971557027471499251944147615211208707824139798226892219997643159592115892771887877878501429430954149503337661008719361858096851618278916467883)
          (@Arith.Scl.Pack.scaleM cert1317 cert223 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575786526378502895295288528192161496287366992058294135680016498065)
          (nat_lit 6) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 10901527683367959262829633289922211279853436731797352951136321) cert223 cert1145 cert1337))
          (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          30393181647141004159408934886263724041503117886390449200578451423980984532904189275740628065519785516218907983312080450595243167699598145512209590220715012601825685245948833497)
          cert203 cert1160 cert1322) ((cert810).2).1)) (@Arith.Scl.Pack.mul cert1317 (nat_lit
          331359373132541318617177569585638401353441579911662982152702435714042859137588036753822658782409292281037840367788055938820039562841875998596438932963286519272083191964207015367791289068713991)
          false (nat_lit 1) (@Arith.Scl.Pack.ofEq cert1317 cert113 cert1385 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227657887450423567498087374249786457462358127146018324642206472017181768704325018628721621042752937787743836897)
          (nat_lit
          220906249618743271412922187214822054639898328286422052098792850605240115568424249526164771331985724782950466118001598476461912416823551356389966915781517814947064563242585972614853501324877094)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          65403785185383653504557873587618434626661429779103263979791237369589121126399869925224452272995245223797489)
          cert113 cert1151 cert1331) (@Arith.Scl.Pack.scaleP cert1317 cert1102 (nat_lit
          110453124809371635706461093607411027319949164143211026049396425302620057784212124763082385665992862391475233059000799238230956208411775678194983457890758907473532281621292986307426750662438547)
          (nat_lit 2) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          1295573588502205711236594680606405912517970095995486840193817314215048337535359094430383911239883300935626723341246167632614347772008720203339401082022113782974447491281493717694804161)
          cert1102 cert1161 cert1319)) cert1414)))) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          72386559026002688215780807390538200982187705385117895920130185696904966025487179597560736144168682226707288636374434379847951041034602352598229486502777864487840545357016031959291850629831892664320)
          (nat_lit
          325739515617012096971012932348747033440598933022281621840119598121347692004523760376721601522625915608946325399788548481430868411511223529650047382886067278089018849585829206462833729288890974535680)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138327574455446582471217902303183864246748151793969577151594855812372526509102715650902833695547534277219518587127172524)
          false (nat_lit 327679) (@Arith.Scl.Pack.ofEqRev cert1317 cert231 cert248 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451415196900688782193585554116911025)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495025933033010261499)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 3301746156712832347478850723361) cert231 cert1141 cert1341) (@Arith.Scl.Pack.atomP (nat_lit
          42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 42627113) cert248 cert1138 cert1344) cert675)) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          180966397565006720539451317567670631476223522252045829999859226727537759953549401181600129234288551155531748127039679721734966329442018824453588415778266281595837904676348639590633855004938925178880)
          (nat_lit
          144773118052005376431561614781076401964375410770235791840260371393809932050974359195121472288337364453414577272748868759695902082069204705196458967107800996493180944909480566872199874283952049356800)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          552265617568990236021274772850557347034373542028948455810117269065972167826994022160644925641749728868199914938475585088302509550299129713298304491510822392565423293079677244844463668838314591)
          false (nat_lit 327679) (@Arith.Scl.Pack.ofEqRev cert1317 cert659 cert231 (nat_lit
          441812494055192188817019390479741000320830290403707525756207683957169424257830234932921634406140777716607982815101509191317720974501701807112041236959464567114001492686675036986183157019956844)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451421800393002207858280511818357747)
          (@Arith.Scl.Pack.addM cert1317 cert658 cert229 (nat_lit
          331359370541394141612764008108924653607287038778466595702298098848366680688666447705198343170531826565016050691727433294332932398704273900925777982408106882406489513553442567996485018893409251)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357684707511979133232468989698138126547593)
          (@Arith.Scl.Pack.scaleM cert1317 cert205 (nat_lit
          110453123513798047204254669369641551202429012926155531900766032949455560229555482568399447723510608855005350230575811098110977466234757966975259327469368960802163171184480855998828339631136417)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          713001174795511114238699085398153143552159347183339608304659323843512098342296586581892798264798873811109562669939211003927081988864649255327462364639027104693336497969)
          cert205 cert1159 cert1323)) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 140743906519513613026036234894841086793) cert229 cert1142 cert1340)) (@Arith.Scl.Pack.atomP
          (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 3301746156712832347478850723361) cert231 cert1141 cert1341) cert667)) (@Arith.Scl.Pack.mul
          cert1317 (nat_lit
          441812494055192188817021529483265386854173006500963720215638340435210974276655148910893164942435804606367728493496303587939154303189711624745053000206912220743350051603639425269164655407568510)
          false (nat_lit 327679) (@Arith.Scl.Pack.ofEqRev cert1317 cert646 cert229 (nat_lit
          331359370541394141612766147112449040140629754875722790161728755326408230707491361683169873706826853454775796370122227690954365727392283718558789745655554254548025033443180904206996727598847331)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357966195325018160458521062167927808721179)
          (@Arith.Scl.Pack.scaleM cert1317 cert227 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263248551851418182675011147726968068998909199615777)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 5999506407268743487499118526956934123768018609) cert227 cert1143 cert1339))
          (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 140743906519513613026036234894841086793) cert229 cert1142 cert1340) cert651))))))
          (@Arith.Scl.Pack.sum cert1317 (nat_lit
          606633406290569477814543965014523961237766128451862719234961536914590945401850917362310392301238915330801740330367976866571987323102432433853286117810143560042782200244872413263470130056183031719587)
          (nat_lit
          115818825800974842539390904591007137834528730693150061808982411888785525580798442559705113544125483558226416228309320341710847650443442949299057354015132161120026566870782611503162992321071998933749)
          true true (@Arith.Scl.Pack.sum cert1317 (nat_lit
          447382865980240051933626536926990396851630419766927870800117108631418114240335217028361705966030035230844812814342304983575891160647899721517884949407546482897378942800350065281760744656019058204160)
          (nat_lit
          159250540310329425880917428087533564386135708684934848434844428283172831161515700333948686335208880099956927516025671882996096162454532712335401168402597077145403257444522347981709385400163973515427)
          false true (@Arith.Scl.Pack.sum cert1317 (nat_lit
          360518995149036826074689568058344555673005173304786395695960885795132155009750601511288822593027616558796066450692983727758349911402804685791963268753386720874895577534260497370101214535727789514240)
          (nat_lit
          86863870831203225858936968868645841178625246462141475104156222836285959230584615517072883373002418672048746363649321255817541249245095035725921680654159762022483365266089567911659530120291268689920)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          93885154986728340123617075015193894706511763881454790545823147342482332033789219143564797550267608478853142304867964512437070289427813720258323767904527791894504056649547004523463857952012445186)
          false (nat_lit 3839) (@Arith.Scl.Pack.ofLE cert1317 cert628 cert629 (nat_lit
          65609155367196040039327697128264909947844691465393112452022293554628829680083289613267634993951716984045607681284201082808964414023672176274640373203506548318142588196180214895849865827685278466)
          (nat_lit
          28275999619532300084289377886928984758667072416061678093800853787853502353705929530297162556315891494807534623583763429628105875404141543983683394701021243576361468453366789627613992124327166720)
          (@Arith.Scl.Pack.scaleM cert1317 cert232 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646768038545201794322702489)
          (nat_lit 594) cert1376) (@Arith.Scl.Pack.scaleP cert1317 cert227 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263260550864232720161986145964021982867156735652995)
          (nat_lit 256) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 5999506407268743487499118526956934123768018609) cert227 cert1143 cert1339)) cert639))
          (@Arith.Scl.Pack.sum cert1317 (nat_lit
          72386559026002688215780807390538200982187705385117895920130185696904966025487179597560736144168682226707288636374434379847951041038174565189515499394021878724283337465379037768470829086729168486400)
          (nat_lit
          14477311805200537643156161478107640196437541077023579184026037139380993205097435919512147228833736445341457727274886875969590208206920470536406181260137883298200027800710530143188701033562100203520)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138327574455446582471217902303183864246748151793969577151605757340055894468365545284192759208573544426783663418843777980)
          false (nat_lit 327679) (@Arith.Scl.Pack.ofLE cert1317 cert248 cert223 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495025933032925007273)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575808329433869631213814187458741340709926698931757730385918770707)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 42627113) cert248 cert1138 cert1344) cert1368 cert714)) (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138327574455446582471217902303183864246748151793969577151594855812628268146669584400912476010142677767077464310204499820)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofLE cert1317 cert237 cert225 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495024115962204919617)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906442004892118226575461057511495832272053348347999580203)
          cert1447 (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 255741637566868750009639012848986777027415315031945817) cert225 cert1144 cert1338) cert850))))
          (@Arith.Scl.Pack.sum cert1317 (nat_lit
          14477311805200537643156161478107640196437541077023579184026037139380993205097435919512147228833736445341457727274886875969620662828878224857012800361641654797223407410524695200228833139505579687936)
          (nat_lit
          144773228505128888237761266609425924189698167607911269250818391143791837956418264414436539106375143654615469788750785007026475499625654487478388368040955422348179850033997652781480552260658393827491)
          false true (@Arith.Scl.Pack.mul cert1317 (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138327574455446582471217902303183864246748151793970041852247287366592602544580713726764273184364695666507397966606225276)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofLE cert1317 cert237 cert222 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495024115962204919617)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896985253276449859460406339290029355901312854685717850171483282004401305659)
          cert1447 (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 464700652431554220076035477998075861436187071004676457348971433671273) cert222 cert1146
          cert1336) cert724)) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          123057260797328083764874576819297312486065812697952048305151369594323551046071774479640479168277441963350384656313435499362782736895675917213461164381076765689129651891598876841549237594672813033635)
          (nat_lit
          21715967707800804472886689790128611703632354909959220945667021549468286910346489934796059938097701691265085132437349507663692762729978570264927203659878656659050198142398775939931314665985580793856)
          true false (@Arith.Scl.Pack.ofLT cert1317 (@Arith.Scl.RealTerm.scale (nat_lit 65536) cert218)
          (@Arith.Scl.RealTerm.add cert114 cert1457) (nat_lit
          7238655902600268821578080739053820098218770538511789592013018569690496602548717959756073614316314791667571246182217117510355239229362769123579766800744637622744908271130201327887169947692291391488)
          (nat_lit
          115818604894727814943296496080243492387847042159440258713138351024633054443523056519884405553961127171682813410131218381852427497666313148089881397580332128066384743620468675513662067646980521642147)
          (@Arith.Scl.Pack.scaleM cert1317 cert218 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291234074627558404102267184709434667285754842571550347591656505502893413466007555087300535387725031925833)
          (nat_lit 65536) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          1534323593187829856189366462317502820954856355838671598045854932037952491091758194490545307935708553) cert218
          cert1150 cert1332)) (@Arith.Scl.Pack.addP cert1317 cert114 cert1457 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374095705832010949383932714219175887544885838139983354013721349311669910326659235)
          (nat_lit
          115818494441604301145249291824861121571500328616188633472208297115047945640779487356097177830669891562731661818199095007756721665655363764157167178404444583180546603637114661792312755977070194982912)
          cert1461 (@Arith.Scl.Pack.scaleP cert1317 (1 : ℝ) (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646845495025933032967634387)
          (nat_lit 1048576) cert1346)) ((((@Arith.Scl.Rules.log_rules true cert114)).2).1 (@Arith.Scl.RealTerm.weaken
          (@Arith.Scl.RealTerm.zero) cert114 cert1068))) (@Arith.Scl.Pack.mul cert1317 (nat_lit
          331359370541394111219584499971444880731694868621203932886764855185978498998206938702332457551539637623063432806966392634028515056304604648817858942564066416306307955053692259825612101226586621)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEqRev cert1317 cert861 cert209 (nat_lit
          220906247027596064015329117600628534018151616986757818604701283827156286559876150474462049567028626562555798726962635575061593839514405216873617171937701388683607763729691611198765504954489458)
          (nat_lit
          110453123513798047204255382370816346713543251634446114282063571358822212438330788227870407984511011060507634080003757058966921216790199431944241770626365027622700191324000648626846596272097163)
          (@Arith.Scl.Pack.addM cert1317 cert225 cert203 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427905930521616984489075441779485797858717998517717935688569)
          (nat_lit
          110453123513798016811073735229812187304608365361516888550791698718353542990712363246738758331419675410963866603588559678076805263716977310943095554953212313241828277931832893200247787018800889)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 255741637566868750009639012848986777027415315031945817) cert225 cert1144 cert1338)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          30393181647141004159408934886263724041503117886390449200578451423980984532904189275740628065519785516218907983312080450595243167699598145512209590220715012601825685245948833497)
          cert203 cert1160 cert1322)) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          9205184228153986250019468869167001000147116748902059908915701956629681161982132640992771525757978516075007202171281692677155153600913563304462777)
          cert209 cert1156 cert1326) cert883))))) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          65147903123402419394202726651483284697957196293812658956253402865531632505697626290353013325586657547912250841722647029968778663916570203756699463037501705396391827984564529626419531482853892227072)
          (nat_lit
          50670922677572423145188177939523853136571534399337402852729009023253893075100816269352100218538826010314165386586673311742068986526872745542357890977630455723634738886218081876743460838218106706677)
          false true (@Arith.Scl.Pack.sum cert1317 (nat_lit
          21715967707800806464734242217161460294656311615535368776039055709071497596161227547980350608127269916252811888491748372650666509782715787491186575684786587786849192228668193744793010969689625395200)
          (nat_lit
          43431935415601612929468484434321824403300884678277290180214347156460134909536398742372662717459387631659438953230898657318112154133854416265512887352715117609542635755896335881626520513164266831872)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          331359370541394141612766147112449040140629754875722790161728755326408349550799980895696267824207609806103697028987859690104164272807552909716592036205850033368670535715762233654678512110742575)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEq cert1317 cert220 cert886 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951115597854992515369697731593495063182052969406747316828523740206387285879269333890635197339505)
          (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605605981636193667972976588598658690505842036472489992372570777744370856747185288889021509628464148429882964320787876913403070)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 35994077130858706199253195080734245853216856507234529301711212111360966225692042397770294881)
          cert220 cert1149 cert1333) (@Arith.Scl.Pack.addP cert1317 cert215 cert214 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569166575202265016310555242786084391249787789706564723975669763296978026552781183559989906342924249570192550558820353643)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802862412469618465707960278043415904421450786684700285807846802074607559769158736107837949638557805505633394128237318093049427)
          (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          2787974541725074946291634492459126413713809579935399872335390791763298229825734538487844277404075166617525852719257)
          cert215 cert1152 cert1330) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          118843305831237984669042434464752829518663310624388823058226277179653582895481556480124187139306858787899102304285125415041)
          cert214 cert1153 cert1329)) cert923)) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          21715967707800806464734242217160364108618857363634206725176331653511753767316060255344849833598658191481235968012569012855701005255756178618861359140790945725545086075291972207532078274983845756928)
          (nat_lit
          21715967707800806464734242217161460294682027314643083455038015502948381142220338487027812883860729440178202985218329644462411148878098237646651528211924171883997549680604363674094442238180421074944)
          false false (@Arith.Scl.Pack.mul cert1317 (nat_lit
          331359370541394141612766147112432313669110982721469218828984552818477688099915470204846951806620150626849914062691787915888992389766787393476278063061385280235978486256286197014344456100217373)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEqRev cert1317 cert926 cert212 (nat_lit
          220906247027596094408510764741615966955567731096228288559128271339362785459142285710013382655940649215331631568939545507142519132622709504384263584917228287855117635478258543882720484107142458)
          (nat_lit
          110453123513798047204255382370816346713543251625240930269856281479114902640773184494833569150679501411518282493752242408746473257144077889092014478144156992380860850778027653131623971993074915)
          (@Arith.Scl.Pack.addM cert1317 cert208 cert207 (nat_lit
          110453123513798047204255382370816346713150861196961592300629558957116779601659403065443650501938831816812357605328292224916201271785760145329961606068588755382838133395766995659721044768161585)
          (nat_lit
          110453123513798047204255382370799620242416869899266696258498712382246005857482882644569732154001817398519273963611253282226317860836949359054301978848639532472279502082491548222999439338980873)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          392390428279337753280026151685963967504384162279640733670119334779574518045783672068587304011667760856301648482769070068580365251078499366211988199472801)
          cert208 cert1157 cert1325) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          16726471126381725974233795410872726556737711680904583153559081607133753072658159762822614758470714960478547131961275702718292979138996564353946802933593628653513)
          cert207 cert1158 cert1324)) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          215946696370312159071609397267110277915070550259926350370378166511761684681346649982905751223592799166929442352131182158105690939025440529)
          cert212 cert1155 cert1327) cert951)) (@Arith.Scl.Pack.mul cert1317 (nat_lit
          331359370541394141612766147112449040141022145304002127915008781478094194674992957870907789365550681155062911761754297553442552930879184534403252078429018736022911829843206232820044589815985429)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEqRev cert1317 cert957 cert208 (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138324786480904857396271610668691405120334437984389177051070088867360687175394891840502912965945282238427899568648878242)
          (nat_lit
          110453123513798047204255382370816346713935642053520267807189611260488707536668171390002931969279070486371506641419859569053375879809095667042564903034126895519998863897923994392145021167107187)
          (@Arith.Scl.Pack.addM cert1317 cert222 cert215 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984323875144996351966187219073359749589982311575840818568584061533963113)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569160999253181566160662659517099472996960362087404853175925092515394499956321532090912930654369441419859315507114915129)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 464700652431554220076035477998075861436187071004676457348971433671273) cert222 cert1146
          cert1336) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          2787974541725074946291634492459126413713809579935399872335390791763298229825734538487844277404075166617525852719257)
          cert215 cert1152 cert1330)) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          392390428279337753280026151685963967504384162279640733670119334779574518045783672068587304011667760856301648482769070068580365251078499366211988199472801)
          cert208 cert1157 cert1325) cert973)))) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          21715967707800806464734242217161460294656311615535368776039055709071489807646153879268220843351158101374251991877309654936457279789748954928812865753508532860083740665161401309654975171839633326080)
          (nat_lit
          28954954969771616680453935722362392841915222783802034076689953314182403267454662390083879375187667908939913394709363656805611706737123790613545025224121922863550998221056680567088485666378473380597)
          false true (@Arith.Scl.Pack.mul cert1317 (nat_lit
          331359370541394141612766147112449040140629754875722790161728755326408230707491361683169873708361177083957702512776331404670063473354323653088575222068916822205867624895651265100936510800775655)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofEq cert1317 cert221 cert976 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591931278980106949129788420070365631660520607685816937553866025149235854866482739159503449)
          (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138327574455446582472752225932365771233796224455540275053283958021428054614383099884652001599746415410234453771641272206)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 844393968947855000155727062274525742646865540887897552473497609640159450293808130937) cert221
          cert1148 cert1334) (@Arith.Scl.Pack.addP cert1317 cert220 cert218 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951187586009254232782096237983656531673759403119761785887127162630610007811720717975430737929267)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291237143274744779761979563442359302291396752284262024934852597212757489370989738603689516478340903342939)
          (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 35994077130858706199253195080734245853216856507234529301711212111360966225692042397770294881)
          cert220 cert1149 cert1333) (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          1534323593187829856189366462317502820954856355838671598045854932037952491091758194490545307935708553) cert218
          cert1150 cert1332)) cert1070)) (@Arith.Scl.Pack.sum cert1317 (nat_lit
          28954623610401075286312322956215280392875082154047158353899791585437208753277878379726955284225409308848382212014873380390991939342835640982899552516713547220502715823159009287795766980974460665856)
          (nat_lit
          331359370541394141612766147112449040140629754875722790161728745194514176784010356924090962258600091531182694490276414619767394288149630645472707408375643048282397897671279292718685404012714741)
          false true (@Arith.Scl.Pack.mul cert1317 (nat_lit
          441812494055192188817021529483265386854173006500963719999691644064898815205045751643782887027365254346441378967512106024032469777570123916365044441478173022773784115953964375118953963943091746)
          false (nat_lit 65535) (@Arith.Scl.Pack.ofLE cert1317 cert212 cert1083 (nat_lit
          110453123513798047204255382370816346713543251625240929837962888738490584497554389960613013320538400891665581752995909385223103894450777923280512030958558658521976146515663336920242093942193857)
          (nat_lit
          331359370541394141612766147112449040140629754875722790161728755326408230707491361683169873706826853454775797214516196638809365883119345993084532410519614364251807969438301038198711870000897889)
          (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          215946696370312159071609397267110277915070550259926350370378166511761684681346649982905751223592799166929442352131182158105690939025440529)
          cert212 cert1155 cert1327) (@Arith.Scl.Pack.addP cert1317 cert221 cert1082 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932967768044844839788731524490180712005901416898713348970972144455135185383326775765323)
          (nat_lit
          220906247027596094408510764741632693427086503250481860107819170217605487138327574455446582471217902303183864246748151793969577151594855812372526509102715650902836997293845903013328543225132566)
          (@Arith.Scl.Pack.atomP (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit 844393968947855000155727062274525742646865540887897552473497609640159450293808130937) cert221
          cert1148 cert1334) (@Arith.Scl.Pack.scaleP cert1317 cert232 (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374075896984788575797427906186263254551357825451418498646922951506664271612566283)
          (nat_lit 2) cert1353)) cert1089)) (@Arith.Scl.Pack.ofLT cert1317 cert1512 cert114 (nat_lit
          220906247027596094408510764741632693427086503250481860107819160085711433214846569696367671022991140379590762366902318913935383338765697931253531520830757210142414543657557943407015493686055506)
          (nat_lit
          110453123513798047204255382370816346713543251625240930053909585108802743569163787227723291235608951151591932123374095705832010949383932714219175887544885838139983354013721349311669910326659235)
          (@Arith.Scl.Pack.scaleM cert1317 cert66 (nat_lit
          110453123513798047204255382370816346713543251625240930053909580042855716607423284848183835511495570189795381183451159456967691669382848965626765760415378605071207271828778971703507746843027753)
          (nat_lit 2) (@Arith.Scl.Pack.atomM (nat_lit 42627112) (nat_lit
          55226561756899023602127691185408173356771625812620465026954792554401371784581893613861645617804475575795966061687037948492394287898713953093131627275678912725709249323422747512966516483817193)
          cert1162 (nat_lit
          5065947026961740502379539455724113380961796550939922916440017096906414578940559497494135979220380211226818066523322425286124606633)
          cert66 cert1154 cert1328)) cert1461 cert1844)))))));
        let cert1853 := (@Arith.Scl.RealTerm.notLe cert87 (@Arith.Scl.RealTerm.zero) (@Arith.Scl.revLe
          (@Arith.Scl.RealTerm.le cert87 (@Arith.Scl.RealTerm.zero)) cert1102 (@Arith.Scl.RealTerm.zero) (((cert1107).2).1
          (@hdn)) cert1851));
        (@Arith.Scl.Pack.finish (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          8619968340769194482090754949673617320963176997738025479217690388545003758008955638086944968242380610254037016100092148780822753906250000)
          (@Arith.Scl.Pack.sum cert440 (nat_lit
          6949204979908672686118931723716007720091983848677590561762500198455637072566273719980347501692678944605539543736450718935230250912369168)
          (nat_lit
          1670763360860521795971823225957609600871193149060434917455190190089366685442681918106597466549701665648497472363641429845592502993880832)
          true false (@Arith.Scl.Pack.sum cert440 (nat_lit
          3449451801308694866799281259884765718611611509391688228115626039790910688967267404676292309176805199226092185800229676205629562762395150)
          (nat_lit
          3499753178599977819319650463831242001480372339285902333646874158664726383599006315304055192515873745379447357936221042729600688149974018)
          true false (@Arith.Scl.Pack.sum cert440 (nat_lit
          1176984154078287487084115860871006176525368051434387656842510014576074700403278939213715555958026098270053828040482508483835237667285830)
          (nat_lit
          2272467647230407379715165399013759542086243457957300571273116025214835988563988465462576753218779100956038357759747167721794325095109320)
          true false (@Arith.Scl.Pack.sum cert440 (nat_lit
          81500660926167594453214406378949846142952183166676559413492706739490347791784761689074632789093032828919931881507139745657795600000000)
          (nat_lit
          1095483493152119892630901454492056330382415868267711097429017307836584352611494177524640923168933065441133896158975368738177442067285830)
          false true (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842165832868774917772836495906965494830310208955885701134171061659225347947784332394659487968483912137264631475764062500)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert440 cert217 cert224 (nat_lit
          159180978371421082916434387458886418247953482747415155104477927573179455483121855757038030874210911049066934018699485866754150390625)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753458183748438901549893437778764721613671875)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 30554775260095415513833871722565041205405616863737617772014410400390625) cert217 cert264
          cert458) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 18931631984217752137120520883557062890625) cert224 cert258 cert466) cert755))
          (@Arith.Scl.Pack.sum cert440 (nat_lit
          1054733162689036095404294251302581407310939776684372817722270950555827945423388610909368026288484523628734843933358150720596314194191430)
          (nat_lit
          40750330463083797226607203189474923071476091583338279706746357280756407188105566615272896880448541812399052225617218017581127873094400)
          true false (@Arith.Scl.Pack.mul cert440 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881164550889555)
          true (nat_lit 6625) (@Arith.Scl.Pack.ofLT cert440 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881164550889555)
          cert758 (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 108305) (1 : ℝ) cert251 cert765) (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.mul cert440
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881176280754275)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert440 (@Arith.Scl.RealTerm.zero) cert237 (nat_lit 0) (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881176280754275)
          cert758 (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 11729973025) cert237 cert252 cert764) cert720)))) (@Arith.Scl.Pack.sum cert440 (nat_lit
          2109466325378072190808588502605162814621879553368745635444541901111655890846777221818736052576969047257469687866716309858960617095109320)
          (nat_lit
          163001321852335188906576896408596727464363904588554935828574124103180097717211243643840700641810053698568669893030857862833708000000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842165832868774917772836495906965494830310208955916255909431157074739181819506878504232909367595512634517032743829926820)
          false (nat_lit 6625) (@Arith.Scl.Pack.ofEqRev cert440 (1 : ℝ) cert232 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881164550672945)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317259151579279253875)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 108305) (1 : ℝ) cert251 cert765) cert775 cert569)) (@Arith.Scl.Pack.sum cert440 (nat_lit
          81500660926167594453214406378937221761771250352072618982043106195985487752015961591449104398971157496131772316837442707578125000000000)
          (nat_lit
          81500660926167594453362490029659505702592654236482316846531017907194609965195282052391596242838896202436897576193415155255583000000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842165832868774917723522506918946687783667898605883578068311531312349966598064058481083969264735612646260576477050781250)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert440 cert214 cert780 (nat_lit
          159180978371421082916434387458886418247953482747414796697788372271371812140707732592692606017882121327326654266683350019683837890625)
          (nat_lit
          159180978371421082916434387458837104258965463940368871200817511306696499390604617373905458040598962641938081345962910556793212890625)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 358406689585856582903437829636998217147421369995127357143489633907861480712890625) cert214
          cert266 cert456) (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          49313988988018807046283903660446821258216187932752217004295398653153812745716410354347324371337890625) cert209
          cert270 cert452) (cert784).1)) (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842165833447226678357444150752555611259050181761788699978945176544070517154672823589438290769131157005527950217121093750)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert440 cert788 cert207 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590911803829654167158329008594331551528860919921875)
          (nat_lit
          159180978371421082917012839219471025902799072863843895077283830572024229598006700926242868993935271132440122562673976421356201171875)
          (@Arith.Scl.Pack.negM cert440 cert223 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590911803829654167158329008594331551528860919921875)
          cert790) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          578451760584607654845590116428739972805872444069514019469331335333115554683154677756324806356718540191650390625)
          cert207 cert272 cert450) (cert793).1))))) (@Arith.Scl.Pack.sum cert440 (nat_lit
          1181759771570977164944943372328582918077703563631135723344998544836582290839820870165584956822216154850264816745759837192386769752384768)
          (nat_lit
          2317993407029000654374707091502659083402668775654766610301875613828144092759185445138470235693657590529182541190461205537213918397589250)
          false false (@Arith.Scl.Pack.sum cert440 (nat_lit
          652005287423236893451857880963727603920532878767272811600859416430886937672334159928239766877160428361871877153996701499753136088064000)
          (nat_lit
          529754484147740271493085491364855314157170684863862911744139128405695353167486710237345189945055726488392939591763135692633633664320768)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956749627389380789980939320119101822694710582427539482136929144012535319414027460823670488490411070252516599951904176335980500)
          false (nat_lit 2047) (@Arith.Scl.Pack.ofEqRev cert440 cert232 cert205 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317256610749822308625)
          (nat_lit
          159180978378206306464355593480433700853869211963167272435004178801189296956782044436551070231236373956386454760282695293426513671875)
          cert800 cert801 cert573)) (@Arith.Scl.Pack.sum cert440 (nat_lit
          285252501369237488133442272228005775728314135363833233503660984721156910038853310545707808662364475613998626238165498448349314500000000)
          (nat_lit
          244501982778502783359643219136849538428856549500029678240478143684538443128633399691637381282691250874394313353597637244284319164320768)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          1114267583473583938021258875890647561438727091264973568373675721567019179839270744319171127587361232867182133742833978313864509765625)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert440 cert804 cert203 (nat_lit
          955085870228526497498606324753318509487720896484490930626867748767728293471224217545446218293100394506231521509817785400809089843750)
          (nat_lit
          159181713245057440522652551137329051951006194780482637746807972799290886368046526773724909294260838360950612233016192913055419921875)
          (@Arith.Scl.Pack.scaleM cert440 cert223 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590907703048850065751038586918302964233468181640625)
          (nat_lit 6) (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 2050390402050703645210838014293647696369140625) cert223 cert259 cert465)) (@Arith.Scl.Pack.atomP
          (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          734873636357606218163678442633703052712033067482642330014671336170789509157182815155855008721906266814476698935031890869140625)
          cert203 cert275 cert447) ((cert810).2).1)) (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842165832868774917772836495906965494830310208955916255909431157074739181819506878504232909367595512496923495161873911876)
          false (nat_lit 767) (@Arith.Scl.Pack.ofEqRev cert440 cert231 cert248 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756179665613997323130625)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881164550781251)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 137592267167227650625) cert231 cert254 cert762) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1) cert248 cert250 cert816) cert675)))) (@Arith.Scl.Pack.sum cert440 (nat_lit
          611254956930623803344697589168478906948111533636981317271662946780213632326107768384735859317996397902062850202544952747223085013280000)
          (nat_lit
          1706738450098376851030009502334180176454557242017785293030212667047930460433077676753734376375661192627119690987916252789990833384309250)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          795904891836749743938408319229790243422020226089819423530811128620069833757952823417624816820307809768311002867897073889613391944375)
          false (nat_lit 767) (@Arith.Scl.Pack.ofEqRev cert440 cert659 cert231 (nat_lit
          636723913465328661021973931770903825174066743342404268426333170492115118179415453826715063381055693313627205111442223741281613512500)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756454850148331778431875)
          (@Arith.Scl.Pack.addM cert440 cert658 cert229 (nat_lit
          477542935093907578105539544312017406926113260594989113321855212364160402600878084235805309941803576858943422257055461406707763671875)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683782854386762334573849840625)
          (@Arith.Scl.Pack.scaleM cert440 cert205 (nat_lit
          159180978364635859368513181437339135642037753531663037773951737454720134200292694745268436647267858952981140752351820468902587890625)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          6785223547921206021547282605915729215752117330526220673234581378244674845641316791984257501702657003965437412261962890625)
          cert205 cert274 cert448)) (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 14901930495546590700940625) cert229 cert255 cert761)) (@Arith.Scl.Pack.atomP (nat_lit 108304)
          (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 137592267167227650625) cert231 cert254 cert762) cert667)) (@Arith.Scl.Pack.sum cert440 (nat_lit
          489003965557005566719286438273699076857713099000059356480956287369076886257266799383274762565382501745070089098423557033205335726400000)
          (nat_lit
          1217734484541371284310723064060481099596844143017725936549256379678853574175810877370459613810278690882049601889492695756785497657909250)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          636723913485684331665737549835545672991813930989660620417911832511818862314149478363639013757008465813893345180239006553652780893750)
          false (nat_lit 767) (@Arith.Scl.Pack.ofEqRev cert440 cert646 cert229 (nat_lit
          477542935114263248749303162376659254743860448242245465313433874383864146735612108772729260317756349359209532521991253125897529171875)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683812658247753427755251721875)
          (@Arith.Scl.Pack.scaleM cert440 cert227 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116453069844173997084375299176390625)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1613953582320173505865374390625) cert227 cert256 cert760)) (@Arith.Scl.Pack.atomP (nat_lit
          108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 14901930495546590700940625) cert229 cert255 cert761) cert651)) (@Arith.Scl.Pack.mul cert440
          (nat_lit
          135303831615707920478969229340053455510760460335302881838806264408761508241756764152273290423364298986894400209943632861865055295323250)
          false (nat_lit 8) (@Arith.Scl.Pack.ofLE cert440 cert628 cert629 (nat_lit
          94553501152624123252362026150578532439284368751964602132059907128005101053651197537000393542915757174082175867252450426785394451323250)
          (nat_lit
          40750330463083797226607203189474923071476091583338279706746357280756407188105566615272896880448541812812224342691182435079660844000000)
          (@Arith.Scl.Pack.scaleM cert440 cert232 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317256610749822308625)
          (nat_lit 594) cert800) (@Arith.Scl.Pack.scaleP cert440 cert227 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116456297751338637431387029925171875)
          (nat_lit 256) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1613953582320173505865374390625) cert227 cert256 cert760)) cert639)))))) (@Arith.Scl.Pack.sum
          cert440 (nat_lit
          815006421134025036984804128869836508222152313471204498523900355557459706327556386198546847733517459456260770648505933273400473526904832)
          (nat_lit
          855756939726496758987019097087773092649040835589230418931289834531906979115125531908050618816184206192236701715135496572192029466976000)
          false false (@Arith.Scl.Pack.sum cert440 (nat_lit
          448253635093921769492679235084224153786237007416721076774209930088320479069161232824853253598349180140975977179876238567592932946904832)
          (nat_lit
          366752786040103267492124893785612354435915306054483421749690425469139227258395153373693594135168279315284793468629694705807540580000000)
          false false (@Arith.Scl.Pack.sum cert440 (nat_lit
          244501982778502783359643219136849538428856549500029678240478143684538443128633399691638955982520025814793835277298285626899561499999232)
          (nat_lit
          203751652315418986133036015947374615357380457916691398533731786403782035940527833133214297615829154326182141902577952940693371446905600)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842165832868774917772836495906965494830310208955916255909431157074739181821557268906283613012806350648809410025470703124)
          false (nat_lit 767) (@Arith.Scl.Pack.ofLE cert440 cert248 cert223 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881164550781249)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590911803829654167158329008594331551528860919921875)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 1) cert248 cert250 cert816) cert790 cert714)) (@Arith.Scl.Pack.sum cert440 (nat_lit
          81500660926167594453214406378949846142952183166676559413492714561512814376211133230545793760897128373404244146950673538992831546905600)
          (nat_lit
          122250991389251391679821609568424769214428274750014839120239071842269221564316699902668503854932025952777897755627279401700539900000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842165832868774917772836495906965494830310208955916255909431157074739181819506878504407708610328699026068511690748230100)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert440 cert237 cert225 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317257881152820808225)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252291253926530942708810630537927421875)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 11729973025) cert237 cert252 cert764) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 174799242733186391552749373376640625) cert225 cert257 cert759) cert850)) (@Arith.Scl.Pack.mul
          cert440 (nat_lit
          477542935114263248749303162376659254743860448242245465313433874383864146735612108994798843183328226378038663107919060162892733984375)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert440 cert224 cert727 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753420320484470466045619196736997607487890625)
          (nat_lit
          318361956742842165832868774917772836495906965494830310208955916255909431157074739403889089763007741907572617488722323165285246093750)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 18931631984217752137120520883557062890625) cert224 cert258 cert466) (@Arith.Scl.Pack.addP
          cert440 cert223 cert222 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590911803829654167158329008594331551528860919921875)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369812977285933353574749243608894390771636424326171875)
          cert790 (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 222067532494101458294559811138073513755259775390625) cert222 cert260 cert464)) cert749))))
          (@Arith.Scl.Pack.sum cert440 (nat_lit
          122250803261600484132629759666756079367627713284153412243139662472649265186313140174571110364518555256649615876151202095769790580000000)
          (nat_lit
          244501982778502783359495134118856275068287592770330009506550762996489962072082013199122483770649724058635177592478492610037750000000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542200240626891143084998698265935029795755016224266574764306533786192134035703806918399861400606471287562016215633186600744453125)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert440 cert861 cert209 (nat_lit
          318361221869205808226650611239330202792854253461762827566625901584573260367565581999004351023495336203858047849544027981064855781250)
          (nat_lit
          159180978371421082916434387458935732236941501554461439008138404949212931766470121807914048837905270267429514166671605205535888671875)
          (@Arith.Scl.Pack.addM cert440 cert225 cert203 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439251941655441064569925705131791174140625)
          (nat_lit
          159180243497784725310216223780443784544900770714347672462147943456618544789028212408094597584243394548416983279618322849273681640625)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 174799242733186391552749373376640625) cert225 cert257 cert759) (@Arith.Scl.Pack.atomM (nat_lit
          108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          734873636357606218163678442633703052712033067482642330014671336170789509157182815155855008721906266814476698935031890869140625)
          cert203 cert275 cert447)) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          49313988988018807046283903660446821258216187932752217004295398653153812745716410354347324371337890625) cert209
          cert270 cert452) cert883)) (@Arith.Scl.Pack.sum cert440 (nat_lit
          122250991389251391679821609568424769214428274750014930873198769964797870475730267485116860702343349997347525794616341766092437500000000)
          (nat_lit
          122250991389251391679673524550431505853859318020315078633351993031692091596351745714005623068306374061287651797862150843945312500000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542935114263248749303162376659254743860448242245823723432695174991681545821357363737737118528710927138772635220085023798583984375)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert440 cert220 cert886 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954712973691203706788676030903027555986930940153640681574462890625)
          (nat_lit
          318361956742842165832868774917772836495906965494830668618954737047036968572130153656949061087625683371151841695066444342224121093750)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 2604846165884121077408349088898696866816163617199590087890625) cert220 cert262 cert462)
          (@Arith.Scl.Pack.addP cert440 cert215 cert214 (nat_lit
          159180978371421082916434387458886418247953482747415155107787193062499349555763147067822160227003571789110900449115278599578857421875)
          (nat_lit
          159180978371421082916434387458886418247953482747415513511167543984537619016367006589126900860622111582040941245951165742645263671875)
          (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 3309234934544633977225777476912406787751455334427102692798020718414306640625) cert215 cert265
          cert457) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 358406689585856582903437829636998217147421369995127357143489633907861480712890625) cert214
          cert266 cert456)) cert923)) (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542935114263248748724705275123069741637961016855775911531222780047232798249006695334465110571773676904889835399026734161376953125)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert440 cert926 cert212 (nat_lit
          318361956742842165832290317816236651493684478230623384291457067440735683080876545196273240193997388806795447278690831184387207031250)
          (nat_lit
          159180978371421082916434387458886418247953482786232391620074155339311549717372461499061224916574384870109442556708195549774169921875)
          (@Arith.Scl.Pack.addM cert440 cert208 cert207 (nat_lit
          159180978371421082916434382117934840900576585599636969159784981756850481521808506940696602309428427029867974328730291843414306640625)
          (nat_lit
          159180978371421082915855935698301810593107892630986415131672085683885201559068038255576637884568961776927472949960539340972900390625)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          5340951577347376897147778185944692976371104234056728862650213151129823689424815823427586966037750244140625)
          cert208 cert271 cert451) (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          578451760584607654845590116428739972805872444069514019469331335333115554683154677756324806356718540191650390625)
          cert207 cert272 cert450)) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 38817236515596197211356834138835091908151471477322268415425644800390937668609619140625) cert212
          cert267 cert455) cert951))))) (@Arith.Scl.Pack.sum cert440 (nat_lit
          326002643704670361774657836773404381511518003023978668041521241987011473036976630532796455626573837747378798690734962738810568000000000)
          (nat_lit
          529754296021826397212361260314368711137522832565251750889768592544895506078148901375254163189610368444857903024400533833381461466976000)
          false false (@Arith.Scl.Pack.sum cert440 (nat_lit
          122250991389251391679821610935708373015356760419846054721233309650028479184669489593334392874426144040929357533610804533137872500000000)
          (nat_lit
          203751652315418970094836225837696008496161242604132613320287932336982993852307140939462062752147693706449441157124158205672695500000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542935114263248749303167717610832091237345390023651254817615820423746815115193723962472165727125159880302865667205207569814453125)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert440 cert957 cert208 (nat_lit
          318361956742842165832868774917772836495906965494830310205646681321364797179848961482839567596651319280380681681762981288655019531250)
          (nat_lit
          159180978371421082916434392799837995595330379895193341049170934499058949635266232241122904569075805879499621183904223918914794921875)
          (@Arith.Scl.Pack.addM cert440 cert222 cert215 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369368842220945150658160123986618243744125904775390625)
          (nat_lit
          159180978371421082916434387458886418247953482747415155101168723193410081601311592113997346651500661120256695063519237162750244140625)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 222067532494101458294559811138073513755259775390625) cert222 cert260 cert464)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 3309234934544633977225777476912406787751455334427102692798020718414306640625) cert215 cert265
          cert457)) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          5340951577347376897147778185944692976371104234056728862650213151129823689424815823427586966037750244140625)
          cert208 cert271 cert451) cert973)) (@Arith.Scl.Pack.sum cert440 (nat_lit
          122250991389251391679821609568424769214428274750014839120239071842341444404334157661704262480828932947600249762244845833620237500000000)
          (nat_lit
          81500660926167578415014616269271239281732967854117774200048860494641549447972983277757800271318760758849191394879312372052458000000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542935114263248749303162376659254743860448242245465313433874384146267204430303366032275315738019326563475633768929037579052734375)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert440 cert221 cert976 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578513318566802979780811524154338488704409994471190869140625)
          (nat_lit
          318361956742842165832868774917772836495906965494830310208955916256191551625916984799229295534926495172224986929358934566388183593750)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 24051024106773658440592300345309051907263409973681640625) cert221 cert261 cert463)
          (@Arith.Scl.Pack.addP cert440 cert220 cert218 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954718183383535475030830847601205353380664572480875080754638671875)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958128236833442533449324198464687325289818844322356878059485633544921875)
          (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 2604846165884121077408349088898696866816163617199590087890625) cert220 cert262 cert462)
          (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 282117863996079733288711248073173364160524600560801604468994140625) cert218 cert263 cert461))
          cert1070)) (@Arith.Scl.Pack.mul cert440 (nat_lit
          318361956742842103183650844801840778444269405680147555468940861307193552531144465928741407309838909214254653886247313953329914062500)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert440 cert206 cert223 (nat_lit
          159180978371421020267216457342954360196315922932732400364462903179238836952607096337829603480184742055925645291915762424468994140625)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590911803829654167158329008594331551528860919921875)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          62649217930115932058051637559814682754740015054948715878625930273253080149959067374398758152464401495456695556640625)
          cert206 cert273 cert449) cert790 cert1077)))) (@Arith.Scl.Pack.sum cert440 (nat_lit
          285252313243323613852718041177519172592103047933577046068350693685335526888732916814847471427118710672985561524955352203327478477984000)
          (nat_lit
          244501982778502783359643219136849538545419784631674704821417898859559979189415984560406691762491657771872341499445181630053982988992000)
          false false (@Arith.Scl.Pack.sum cert440 (nat_lit
          163001321852335188906428812757899692285904366323415906278992802636918279212886639994776144880160458164135642950857052110554040977984000)
          (nat_lit
          122250991390988424946289228419619480306198681610161139789357891048417247675846276820071326546958252508849918574098300092773437500000000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          636723913485684331665737549835545672991813930950843383902315635300462028175338437479594315938126789703654855276785359806851722570250)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert440 cert212 cert1083 (nat_lit
          159180978371421082916434387458886418247953482708597918588881760916597881439702277682758281961929848039258152955926320212554931640625)
          (nat_lit
          477542935114263248749303162376659254743860448242245465313433874383864146735636159796836033976196941664396702320859039594296790929625)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 38817236515596197211356834138835091908151471477322268415425644800390937668609619140625) cert212
          cert267 cert455) (@Arith.Scl.Pack.addP cert440 cert221 cert1082 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578561420615016527097692708755029106808224521291138232421875)
          (nat_lit
          318361956742842165832868774917772836495906965494830310208955916255909431157074739181819506878504232909367595512634518303158558507750)
          (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 24051024106773658440592300345309051907263409973681640625) cert221 cert261 cert463)
          (@Arith.Scl.Pack.scaleP cert440 cert232 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317259151579279253875)
          (nat_lit 2) cert775)) cert1089)) (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542935121048534946442298514138594946088600039691952302179261907879873733774518828403619324055673862694994430071484737396240234375)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert440 cert210 cert1092 (nat_lit
          159180978371421082916434387458886417792628345514426770022682070030019982572524831547862645694499809052866589449070036106109619140625)
          (nat_lit
          318361956749627452030007911055252177153460254525265182279497191877859891161249687280540973629555864809828404981001448631286621093750)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          455325137232988385081795888097934733006012538043047107744752307401817208307247221775054931640625) cert210 cert269
          cert453) (@Arith.Scl.Pack.addP cert440 cert206 cert205 (nat_lit
          159180978371421145565652317574818476299591042562097909844493013076670594204467642843989903398319490853441950220718753337860107421875)
          (nat_lit
          159180978378206306464355593480433700853869211963167272435004178801189296956782044436551070231236373956386454760282695293426513671875)
          (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          62649217930115932058051637559814682754740015054948715878625930273253080149959067374398758152464401495456695556640625)
          cert206 cert273 cert449) cert801) (@cert1098 cert1853)))) (@Arith.Scl.Pack.sum cert440 (nat_lit
          122250991389251391679821609568424769330990433631854855359767249160871099725417228365959613245252897151238491897168017579048437500000000)
          (nat_lit
          122250991389251391679821609568424769214429350999819849461650649698688879463998756194447078517238760620633849602277164051005545488992000)
          false false (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542935114263248749303162376659255199181381374433028749090817034652733302411048304529739239269129497025358973312568668157958984375)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert440 cert211 cert1858 (nat_lit
          159180978371421082916434387458886418247949278646614333458338982126033309043908257245791402050971383780223691415813059116363525390625)
          (nat_lit
          318361956742842165832868774917772836951232102727818695290751834908619424258502791058738337188297745716801667557499509551794433593750)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 4204100800821646138976001921406534629112345118351388280732674460106340504198764801025390625)
          cert211 cert268 cert454) (@Arith.Scl.Pack.addP cert440 cert210 cert217 (nat_lit
          159180978371421082916434387458886418703278619980403540186273846225889448584549907633956861184004423856501006063564479656219482421875)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477988682729975673952883424781476004293321860300661493935029895574951171875)
          (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit
          455325137232988385081795888097934733006012538043047107744752307401817208307247221775054931640625) cert210 cert269
          cert453) (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 30554775260095415513833871722565041205405616863737617772014410400390625) cert217 cert264
          cert458)) (@cert1869 ((cert1014).1 (@Arith.Scl.Pack.concludeLT (nat_lit 12) (nat_lit 169) cert1022 (nat_lit 1691)
          (@Arith.Scl.RealTerm.zero) cert88 (nat_lit 0) (nat_lit 337) cert1034 cert1037 (nat_lit 0) cert528
          (@Arith.Scl.Pack.sum cert1033 (nat_lit 702) (nat_lit 989) true false (@Arith.Scl.Pack.mul cert1033 (nat_lit 351)
          true (nat_lit 1) (@Arith.Scl.Pack.ofLT cert1033 (@Arith.Scl.RealTerm.zero) cert87 (nat_lit 0) (nat_lit 351)
          cert1038 cert1039 cert1853)) cert1053)) (@Arith.Scl.RealTerm.notLe cert216 (@Arith.Scl.RealTerm.zero)
          (@Arith.Scl.revLe cert1875 cert1102 (@Arith.Scl.RealTerm.zero) (@Arith.Scl.skipGuard cert1875
          (@Arith.Scl.RealTerm.le (@Arith.Scl.RealTerm.zero) cert87) (@Arith.Scl.RealTerm.le cert1102
          (@Arith.Scl.RealTerm.zero)) (((cert1107).2).2).1 cert1042) cert1851)))))) (@Arith.Scl.Pack.mul cert440 (nat_lit
          477542935114263248749303162376659254743864652343046286959572850385503435406245141384558900457963908674350975008895172074240412066375)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert440 cert218 cert1888 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127672597714541289857621042191178943090523273155756456276695556640625)
          (nat_lit
          318361956742842165832868774917772836495911169595631131855094892257830837691703851526937858266784965583827701853138715797544855425750)
          (@Arith.Scl.Pack.atomM (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 282117863996079733288711248073173364160524600560801604468994140625) cert218 cert263 cert461)
          (@Arith.Scl.Pack.addP cert440 cert211 cert1517 (nat_lit
          159180978371421082916434387458886418247957686848215976750616934129876122113166481936028104827532849129143904096821456645965576171875)
          (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317259151579279253875)
          (@Arith.Scl.Pack.atomP (nat_lit 108304) (nat_lit
          79590489185710541458217193729443209123976741373707577552238979063977357789268684795454876719626058227341898878158628940582275390625)
          cert276 (nat_lit 4204100800821646138976001921406534629112345118351388280732674460106340504198764801025390625)
          cert211 cert268 cert454) (@Arith.Scl.Pack.scaleP cert440 cert232 (nat_lit
          159180978371421082916434387458886418247953482747415155104477958127954715578537369590909753439252116454683797756317259151579279253875)
          (nat_lit 1) cert775)) (@Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 1) cert114 cert113
          cert1068 (@Arith.Scl.Pack.concludeLE (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 281299) cert114 cert1912
          (nat_lit 31251) (nat_lit 62450) cert1918 (@Arith.Scl.Pack.scaleM cert1919 cert113 (nat_lit 31225) (nat_lit 2)
          (@Arith.Scl.Pack.atomM (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 25) cert113 cert1898 cert1916)) (nat_lit 0)
          cert528 true (@Arith.Scl.Pack.sum cert1919 (nat_lit 188798) (nat_lit 92501) false true (@Arith.Scl.Pack.mul
          cert1919 (nat_lit 94399) false (nat_lit 1) (@Arith.Scl.Pack.ofEq cert1919 cert114 cert1058 (nat_lit 31249)
          (nat_lit 63150) (@Arith.Scl.Pack.atomM (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 1) cert114 cert1897
          cert1917) (@Arith.Scl.Pack.addP cert1919 cert66 cert113 (nat_lit 31875) (nat_lit 31275) (@Arith.Scl.Pack.atomP
          (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 625) cert66 cert1899 cert1915) (@Arith.Scl.Pack.atomP (nat_lit 24)
          (nat_lit 15625) cert1900 (nat_lit 25) cert113 cert1898 cert1916)) cert1064)) (@Arith.Scl.Pack.ofLT cert1919
          cert1512 cert114 (nat_lit 61250) (nat_lit 31251) (@Arith.Scl.Pack.scaleM cert1919 cert66 (nat_lit 30625) (nat_lit
          2) (@Arith.Scl.Pack.atomM (nat_lit 24) (nat_lit 15625) cert1900 (nat_lit 625) cert66 cert1899 cert1915)) cert1918
          cert1844))))))))))) cert528)) (@fun (xarg2 : (@Arith.Scl.RealTerm.lt cert168 cert165)) => (@Arith.Scl.splitGuard
          cert165 cert1947 (@fun (xarg3 : (@Arith.Scl.RealTerm.le cert165 cert1947)) => (@Arith.Scl.Pack.finish (nat_lit
          41904) (nat_lit 6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625)
          cert1992 (nat_lit 278808837688599620069970181033103684697686178262492747544589839792023665938537292480468750000)
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          159710901981154238013177311976414110178900801798330528968579230435015656049293316490330991930) (nat_lit
          119097935707445382056792869056689574518785376464162218576010609357008009889243975990137758070) true false
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          94985520799532027626011019895586503027112795648872984863458563242042343257234507482817915450) (nat_lit
          64725381181622210387166292080827607151788006149457544105120667192973312792058809007513076480) true false
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          33932919821779736119626955022642916952037984160527907872720295514723979612047771825396389538) (nat_lit
          61052600977752291506384064872943586075074811488345076990738267727318363645186735657421525912) true false
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          6813198019118127409117255282977715089977826118385858450427717550990482514742550267779200000) (nat_lit
          27119721802661608710509699739665201862060158042142049422292577963733497097305221557617189538) false true
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          26614054762180185191864278449131699570225883274944759571983271683556572323213086983512500) false (nat_lit 255)
          (@Arith.Scl.Pack.ofLE cert2099 cert217 cert224 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650619955911210805342344840625) (nat_lit
          13307027381090092595932139224565849785112949986356904114528621063600661112407744638671875) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          129219847735001893440625) cert217 cert1978 cert2113) (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          16697769048657073970443515530053867400400390625) cert224 cert1983 cert2108) cert755)) (@Arith.Scl.Pack.mul
          cert2099 (nat_lit 13307027381090092595932139224565849785112933288587855457454650620085131058540344238281251) true
          (nat_lit 2037) (@Arith.Scl.Pack.ofLT cert2099 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540344238281251) (@Arith.Scl.Pack.zeroM
          cert2099) (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit 1) (1
          : ℝ) cert1973 cert2123) (@Arith.Scl.Rules.one_rule)))) (@Arith.Scl.Pack.sum cert2099 (nat_lit
          54239443605323217421019399479330403724120316084284098844585155927466994194610446694021525912) (nat_lit
          6813157372429074085364665393613182350954495404060978146153111799851369450576288963400000000) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          26614054762180185191864278449131699570225866577175710914909301240170262117080690232591524) false (nat_lit 2037)
          (@Arith.Scl.Pack.ofEqRev cert2099 (1 : ℝ) cert232 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540344238281249) (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540345994310275) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit 1) (1
          : ℝ) cert1973 cert2123) cert2129 cert569)) (@Arith.Scl.Pack.mul cert2099 (nat_lit
          26613895986051070645955724193801493558415997672113195883410592968169411916313628763281250) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEq cert2099 cert1969 (@Arith.Scl.RealTerm.neg cert1972) (nat_lit
          13306868604960978050023584969235643773303064383525349934778866648594615784336090087890625) (nat_lit
          13307027381090092595932139224565849785112933288587845948631726319574796131977538675390625) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          158776129114545908554255330206011809868905062505522675783971490515274204254150390625) cert1969 cert1991 cert2100)
          (@Arith.Scl.Pack.atomM (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          9508822924300510334926562805562890625) cert1972 cert1981 cert2110) ((@Arith.Scl.Rules.inv_rules true
          cert155)).1)))) (@Arith.Scl.Pack.sum cert2099 (nat_lit
          20439594057354382227904132741472459066932164165037161142711589929329997418647856511600000000) (nat_lit
          44285787124267828159262159339355148084855841984420382962409077263643315373410952495913076480) false false
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          13626396038236254818234510565955430179418258718310273864818488377853475128443608936600000000) (nat_lit
          6813198019118127409669622175517028887513905446726887277893101551476522290204247575000000000) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          53228109524360370383728556898263399138352573118399507284447220225990137220482847408593750) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEqRev cert2099 (@Arith.Scl.RealTerm.scale (nat_lit 3) cert223) cert1972 (nat_lit
          39921082143270277787796417673697549353239639829811642318169645305394671235379697607421875) (nat_lit
          13307027381090092595932139224565849785112933288587864966277574920595465985103149801171875)
          (@Arith.Scl.Pack.scaleM cert2099 cert223 (nat_lit
          13307027381090092595932139224565849784413213276603880772723215101798223745126565869140625) (nat_lit 3)
          (@Arith.Scl.Pack.atomM (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          699720011983974684731435518286907313413778369140625) cert223 cert1984 cert2107)) (@Arith.Scl.Pack.atomP (nat_lit
          41904) (nat_lit 6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625)
          cert1992 (nat_lit 9508822924300510334926562805562890625) cert1972 cert1981 cert2110) ((((@Arith.Scl.Rules.npowLit
          true (@D) (nat_lit 3) cert528)).2).2).1)) (@Arith.Scl.Pack.mul cert2099 (nat_lit
          26614054762180185194021961623113394091851193151276903429269927935455165196110342089843750) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEqRev cert2099 cert788 cert207 (nat_lit
          13307027381090092595932139224565849785812653300571830142186086138372038371954122607421875) (nat_lit
          13307027381090092598089822398547544306038539850705073287083841797083126824156219482421875) (@Arith.Scl.Pack.negM
          cert2099 cert223 (nat_lit
          13307027381090092595932139224565849785812653300571830142186086138372038371954122607421875) cert2151)
          (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          2157683173981694520925606562117217829629191176997995765615875244140625) cert207 cert1988 cert2103) (cert793).1)))
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          20439594057354451668155661428767179999566478412177045652095160326028405952255584588869708800) (nat_lit
          23846193066913376491106497910587968085289363572243337310313916937614909421155367907043367680) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          26614054762180275609577684152040598957768852099188861526165573341182820250332792433424100) false (nat_lit 767)
          (@Arith.Scl.Pack.ofEqRev cert2099 cert232 cert205 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540342482252225) (nat_lit
          13307027381090183013645544927474749172655918810601006068710922721097689191792449951171875) cert2157
          (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          90417713405702908899387542985522013150611256272101012558133252105712890625) cert205 cert1989 cert2102) cert573))
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          6813198019118127409117255282977715089977821843756981994216781117483587101953818132559815680) (nat_lit
          17032995047795249081989242627610252995311541728486355316097135820131322319201549774483552000) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          26614054762180185191864278449131699570225866577175710914909301240170262117007102080311780) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEqRev cert2099 cert231 cert248 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058466757841988625) (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540344238323155) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          73586396292625) cert231 cert1976 cert2120) (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          41905) cert248 cert1974 cert2122) cert675)) (@Arith.Scl.Pack.mul cert2099 (nat_lit
          66535136905450191726520479014102550762935709876899825453504436797387977809381053806576375) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEqRev cert2099 cert659 cert231 (nat_lit
          53228109524360099130588339789536700977822776588311969996049786177302846750767123172002500) (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058613930634573875) (@Arith.Scl.Pack.addM
          cert2099 cert658 cert229 (nat_lit
          39921082143270006534656200564970851192709843299724114538595135557217718775864715576171875) (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085127974902407595830625)
          (@Arith.Scl.Pack.scaleM cert2099 cert205 (nat_lit
          13307027381090002178218733521656950397569947766574704846198378519072572925288238525390625) (nat_lit 3)
          (@Arith.Scl.Pack.atomM (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          90417713405702908899387542985522013150611256272101012558133252105712890625) cert205 cert1989 cert2102))
          (@Arith.Scl.Pack.atomM (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          3083637936642450625) cert229 cert1977 cert2119)) (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          73586396292625) cert231 cert1976 cert2120) cert667)))))) (@Arith.Scl.Pack.sum cert2099 (nat_lit
          64592310907811309460654603796042642363668808714557914872582613477805995760965874668830097270) (nat_lit
          54505624799634072596138265260646932155116567749604303703427995879202014128278101321307660800) false false
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          47559315860015990937861465588598347131993623573412995404942921316184259192634498958840824950) (nat_lit
          17032995047795318522793138207444295231675185141144919467639692161621736568331375709989272320) false false
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          13626396038236254818234510565955430179955643687513963988433558076279646543881287605095360000) (nat_lit
          33932919821779736119626955022642916952037979885899031416509363239904612648753211353745464950) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          53228109524360370383728556898263399140451733154351421829818586235467369312036279707403750) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEqRev cert2099 cert646 cert229 (nat_lit
          39921082143270277787796417673697549355338799865763566372363935615382235169857998826671875) (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085134142178280880731875)
          (@Arith.Scl.Pack.scaleM cert2099 cert227 (nat_lit
          13307027381090092595932139224565849785112933288587855457454645205127411723285999608890625) (nat_lit 3)
          (@Arith.Scl.Pack.atomM (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          5414957719335254344629390625) cert227 cert1979 cert2112)) (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          3083637936642450625) cert229 cert1977 cert2119) cert651)) (@Arith.Scl.Pack.mul cert2099 (nat_lit
          11310973273926578706542318340880972317345993295299677138836454413301537549584403784581821650) false (nat_lit 2)
          (@Arith.Scl.Pack.ofLE cert2099 cert628 cert629 (nat_lit
          7904374264367515001983690699392114772357082373421186141728062468330567848772963434457821650) (nat_lit
          3406599009559063704558627641488857544988910921878490997108391944970969700811440350124000000)
          (@Arith.Scl.Pack.scaleM cert2099 cert232 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540342482252225) (nat_lit 594)
          cert2157) (@Arith.Scl.Pack.scaleP cert2099 cert227 (nat_lit
          13307027381090092595932139224565849785112933288587855457454656035042850393794688867671875) (nat_lit 256)
          (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          5414957719335254344629390625) cert227 cert1979 cert2112)) cert639))) (@Arith.Scl.Pack.sum cert2099 (nat_lit
          6813198019118127409117255282977715090156950166824879513508028610165035374206583512489272320) (nat_lit
          10219797028677191113675882924466580141518234974320039954131663551456701194124792197500000000) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          26614054762180185191864278449131699570925586589159685599640736758457169430494466845661220) false (nat_lit 255)
          (@Arith.Scl.Pack.ofLE cert2099 cert248 cert223 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540344238239345) (nat_lit
          13307027381090092595932139224565849785812653300571830142186086138372038371954122607421875) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          41905) cert248 cert1974 cert2122) cert2151 cert714)) (@Arith.Scl.Pack.mul cert2099 (nat_lit
          39921082143270277787796417673697578677805605368437656070826810747877739039549969521484375) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEq cert2099 cert224 cert727 (nat_lit
          13307027381090092595932139224565849785112916590818806800380680176569601004672943837890625) (nat_lit
          26614054762180185191864278449131728892692688777618849270446130571308138034877025683593750) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          16697769048657073970443515530053867400400390625) cert224 cert1983 cert2108) (@Arith.Scl.Pack.addP cert2099
          cert223 cert222 (nat_lit
          13307027381090092595932139224565849785812653300571830142186086138372038371954122607421875) (nat_lit
          13307027381090092595932139224565879106880035477047019128260044432936099662922903076171875) cert2151
          (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          29321767102188459163670805393812850968604382558837890625) cert222 cert1985 cert2106)) cert749))))
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          20439594057354382226799398956393823966204132091225399927989559760132652995148556714280000000) (nat_lit
          34066030742279690369338866304253108188912435658378903775438436119069361133129544607027660800) false false
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          10219797028677191113123502850519490329942497758946559770996698803246842752324112160500000000) (nat_lit
          10219797028677191113675896105874333636261634332278840156992860956885810242824444553780000000) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          39921082143270277785638683009841759101337881870884999105455854700182979501266063126953125) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEqRev cert2099 cert926 cert212 (nat_lit
          26614054762180185189706543785275909316224948581898676423358391194512750828358605957031250) (nat_lit
          13307027381090092595932139224565849785112933288986322682097463505670228672907457169921875) (@Arith.Scl.Pack.addM
          cert2099 cert208 cert207 (nat_lit
          13307027381090092595932087734691754052037621855428038795532931751425615535434136962890625) (nat_lit
          13307027381090092593774456050584155264187326726470637627825459443087135292924468994140625) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          51489874095733075311433159816661921718868659515523106207275390625) cert208 cert1987 cert2104)
          (@Arith.Scl.Pack.atomM (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          2157683173981694520925606562117217829629191176997995765615875244140625) cert207 cert1988 cert2103))
          (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          398467224642812885585097614367112931640625) cert212 cert1982 cert2109) cert951)) (@Arith.Scl.Pack.mul cert2099
          (nat_lit 39921082143270277787796469163571615766647009110464219363253363112835196261032986538203125) false
          (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2099 cert957 cert208 (nat_lit
          26614054762180185191864278449131670248458764388716547243876993624090549679386435024531250) (nat_lit
          13307027381090092595932190714439945518188244721747672119376369488744646581646551513671875) (@Arith.Scl.Pack.addM
          cert2099 cert222 cert215 (nat_lit
          13307027381090092595932139224565820463345831100128691786649256807234162454157785400390625) (nat_lit
          13307027381090092595932139224565849785112933288587855457227736816856387225228649624140625) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          29321767102188459163670805393812850968604382558837890625) cert222 cert1985 cert2106) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          226913803228743833311694614140625) cert215 cert1980 cert2111)) (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          51489874095733075311433159816661921718868659515523106207275390625) cert208 cert1987 cert2104) cert973)))
          (@Arith.Scl.Pack.sum cert2099 (nat_lit
          10219797027707218817927791942724790877831807975599923629698169019485384429357524618440800000) (nat_lit
          23846233714572471551411074361528317311080627682778980145740267099583976703772019988586860800) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          39921082139481323507530437276268714366530499904687201678508472732364782927177830540784375) false (nat_lit 255)
          (@Arith.Scl.Pack.ofLE cert2099 cert1970 (@Arith.Scl.RealTerm.add cert217 cert215) (nat_lit
          13307027377301138315666158827137014796304633327511490763372257688836557129050445556640625) (nat_lit
          26614054762180185191864278449131699570225866577175710915136215043528225798127384984143750) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          3788954280265980397428834988808299961076364694082392931248573929489898681640625) cert1970 cert1990 cert2101)
          (@Arith.Scl.Pack.addP cert2099 cert217 cert215 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620214350906275346131721875) (nat_lit
          13307027381090092595932139224565849785112933288587855457681564423313874891852038852421875) (@Arith.Scl.Pack.atomP
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          129219847735001893440625) cert217 cert1978 cert2113) (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          226913803228743833311694614140625) cert215 cert1980 cert2111)) (((@Arith.Scl.Rules.weak_mul_rules true cert150
          (@S))).1 (@Arith.Scl.Pack.concludeLE (nat_lit 73786976294838206468) (nat_lit
          5444517870735015416151863481856673447961) cert2223 (nat_lit
          401734511064747568939935701792640804786609147018446916026372) (1 : ℝ) (@S) (nat_lit
          10889035741470030832303726963713346895923) (nat_lit 10889035741470030832229939987418508689453) cert2238
          (@Arith.Scl.Pack.atomM (nat_lit 73786976294838206468) (nat_lit 5444517870735015416151863481856673447961) cert2223
          (nat_lit 73786976294838206469) (@S) cert2222 cert2236) (nat_lit 0) cert528 true (@Arith.Scl.Pack.sum cert2240
          (nat_lit 200867255532373784480856886637790433225626747217010514460727) (nat_lit
          200867255532373784459078815154850371560982399801436401565645) true true (@Arith.Scl.Pack.ofLT cert2240 cert2241
          (@S) (nat_lit 200867255532373784469967850896320402393249233277002329358336) (nat_lit
          10889035741470030832377513940008185102391) (@Arith.Scl.Pack.scaleM cert2240 (1 : ℝ) (nat_lit
          10889035741470030832303726963713346895921) (nat_lit 18446744073709551616) (@Arith.Scl.Pack.atomM (nat_lit
          73786976294838206468) (nat_lit 5444517870735015416151863481856673447961) cert2223 (nat_lit 1) (1 : ℝ) cert2221
          cert2237)) (@Arith.Scl.Pack.atomP (nat_lit 73786976294838206468) (nat_lit
          5444517870735015416151863481856673447961) cert2223 (nat_lit 73786976294838206469) (@S) cert2222 cert2236)
          (@Arith.Scl.RealTerm.notLe (@S) cert2241 (@Arith.Scl.revLe (@Arith.Scl.RealTerm.le (@S) cert2241) cert215
          cert2248 (@Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 64) (@S) (1 : ℝ) cert918)
          (@Arith.Scl.Pack.concludeLT (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit
          44995489479457272037670476) cert2248 cert215 (nat_lit 44406589702997537250543) (nat_lit 683175790477668167053)
          (@Arith.Scl.Pack.addP cert2288 cert237 cert2247 (nat_lit 683178303104841378351) (nat_lit 43723411399892695872192)
          (@Arith.Scl.Pack.atomP (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit 135949) cert237
          cert2256 cert2291) (@Arith.Scl.Pack.scaleP cert2288 cert232 (nat_lit 683178303123323373003) (nat_lit 64)
          (@Arith.Scl.Pack.atomP (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit 18482130601) cert232
          cert2257 cert2290))) (@Arith.Scl.Pack.atomM (nat_lit 135948) (nat_lit 341589151552420621201) cert2259 (nat_lit
          2512627173075349) cert215 cert2258 cert2289) (nat_lit 31) cert528 (@Arith.Scl.Pack.sum cert2288 (nat_lit
          2820160035178933240816288) (nat_lit 42175329444278338796854188) false true (@Arith.Scl.Pack.sum cert2288 (nat_lit
          21861705699354915406496) (nat_lit 2798298329479578325409792) false false (@Arith.Scl.Pack.mul cert2288 (nat_lit
          683178303104841106453) false (nat_lit 31) (@Arith.Scl.Pack.ofLE cert2288 cert237 (@Arith.Scl.RealTerm.zero)
          (nat_lit 683178303104841106453) (nat_lit 0) (@Arith.Scl.Pack.atomM (nat_lit 135948) (nat_lit
          341589151552420621201) cert2259 (nat_lit 135949) cert237 cert2256 cert2291) (@Arith.Scl.Pack.zeroP cert2288)
          (@Arith.Scl.RealTerm.eqLe cert237 (@Arith.Scl.RealTerm.zero) cert720))) (@Arith.Scl.Pack.mul cert2288 (nat_lit
          1366356606191200354204) false (nat_lit 2047) (@Arith.Scl.Pack.ofLE cert2288 cert232 (1 : ℝ) (nat_lit
          683178303086359111801) (nat_lit 683178303104841242403) (@Arith.Scl.Pack.atomM (nat_lit 135948) (nat_lit
          341589151552420621201) cert2259 (nat_lit 18482130601) cert232 cert2257 cert2290) cert2305
          (@Arith.Scl.RealTerm.eqLe cert232 (1 : ℝ) cert569)))) (@Arith.Scl.Pack.sum cert2288 (nat_lit
          21798170197570239059699907) (nat_lit 20377159246708099737154281) false true (@Arith.Scl.Pack.ofLE cert2288
          cert2310 cert2311 (nat_lit 21776308411466814601531875) (nat_lit 21861786103424458168032) (@Arith.Scl.Pack.scaleM
          cert2288 (1 : ℝ) (nat_lit 683178303104841242401) (nat_lit 31875) (@Arith.Scl.Pack.atomM (nat_lit 135948) (nat_lit
          341589151552420621201) cert2259 (nat_lit 1) (1 : ℝ) cert2255 cert2304)) (@Arith.Scl.Pack.scaleP cert2288 cert215
          (nat_lit 683180815732014317751) (nat_lit 32) (@Arith.Scl.Pack.atomP (nat_lit 135948) (nat_lit
          341589151552420621201) cert2259 (nat_lit 2512627173075349) cert215 cert2258 cert2289))
          (@Arith.Scl.Pack.concludeLE (nat_lit 127756) (nat_lit 2085230724467093) cert2324 (nat_lit 133333823506174062299)
          cert2310 cert2311 (nat_lit 132933458684777210625) (nat_lit 133454244066660384) (@Arith.Scl.Pack.scaleP cert2339
          (1 : ℝ) (nat_lit 4170461448934187) (nat_lit 31875) (@Arith.Scl.Pack.atomP (nat_lit 127756) (nat_lit
          2085230724467093) cert2324 (nat_lit 1) (1 : ℝ) cert2321 cert2342)) (@Arith.Scl.Pack.scaleM cert2339 cert215
          (nat_lit 4170445127083137) (nat_lit 32) (@Arith.Scl.Pack.atomM (nat_lit 127756) (nat_lit 2085230724467093)
          cert2324 (nat_lit 16321851049) cert215 cert2323 cert2340)) (nat_lit 0) cert528 false (@Arith.Scl.Pack.sum
          cert2339 (nat_lit 133066913451147129051) (nat_lit 266910055026933248) false false (@Arith.Scl.Pack.ofLE cert2339
          cert2310 cert2347 (nat_lit 132933458684777146875) (nat_lit 133454766369982176) (@Arith.Scl.Pack.scaleM cert2339
          (1 : ℝ) (nat_lit 4170461448934185) (nat_lit 31875) (@Arith.Scl.Pack.atomM (nat_lit 127756) (nat_lit
          2085230724467093) cert2324 (nat_lit 1) (1 : ℝ) cert2321 cert2342)) (@Arith.Scl.Pack.scaleP cert2339 cert2320
          (nat_lit 4170461449061943) (nat_lit 32) (@Arith.Scl.Pack.atomP (nat_lit 127756) (nat_lit 2085230724467093)
          cert2324 (nat_lit 127757) cert2320 cert2322 cert2341)) (@Arith.Scl.Pack.concludeLE (nat_lit 127884) (nat_lit
          267472065371886900625) cert2362 (nat_lit 17136935228376789646709407) cert2310 cert2347 (nat_lit
          17051344167457793991178125) (nat_lit 17118212183800761639968) (@Arith.Scl.Pack.scaleP cert2383 (1 : ℝ) (nat_lit
          534944130743773929135) (nat_lit 31875) (@Arith.Scl.Pack.atomP (nat_lit 127884) (nat_lit 267472065371886900625)
          cert2362 (nat_lit 127885) (1 : ℝ) cert2359 cert2386)) (@Arith.Scl.Pack.scaleM cert2383 cert2320 (nat_lit
          534944130743773801249) (nat_lit 32) (@Arith.Scl.Pack.atomM (nat_lit 127884) (nat_lit 267472065371886900625)
          cert2362 (nat_lit 1) cert2320 cert2358 cert2389)) (nat_lit 0) cert528 false (@Arith.Scl.Pack.sum cert2383
          (nat_lit 17068462379642109946492575) (nat_lit 68472848734679700216832) false false (@Arith.Scl.Pack.ofLE cert2383
          cert2310 cert2392 (nat_lit 17051344167457785838509375) (nat_lit 17118212184324107983200) (@Arith.Scl.Pack.scaleM
          cert2383 (1 : ℝ) (nat_lit 534944130743773673365) (nat_lit 31875) (@Arith.Scl.Pack.atomM (nat_lit 127884) (nat_lit
          267472065371886900625) cert2362 (nat_lit 127885) (1 : ℝ) cert2359 cert2386)) (@Arith.Scl.Pack.scaleP cert2383
          cert2357 (nat_lit 534944130760128374475) (nat_lit 32) (@Arith.Scl.Pack.atomP (nat_lit 127884) (nat_lit
          267472065371886900625) cert2362 (nat_lit 16354573225) cert2357 cert2360 cert2385)) (@Arith.Scl.Pack.concludeLE
          (nat_lit 561712) (nat_lit 177232525166494097) cert2404 (nat_lit 54313970732423186761996) cert2310 cert2392
          (nat_lit 11298573479363998715625) (nat_lit 11342881610637647392) (@Arith.Scl.Pack.scaleP cert2427 (1 : ℝ)
          (nat_lit 354465050332988195) (nat_lit 31875) (@Arith.Scl.Pack.atomP (nat_lit 561712) (nat_lit 177232525166494097)
          cert2404 (nat_lit 1) (1 : ℝ) cert2401 cert2430)) (@Arith.Scl.Pack.scaleM cert2427 cert2357 (nat_lit
          354465050332426481) (nat_lit 32) (@Arith.Scl.Pack.atomM (nat_lit 561712) (nat_lit 177232525166494097) cert2404
          (nat_lit 561713) cert2357 cert2402 cert2429)) (nat_lit 3) cert528 false (@Arith.Scl.Pack.sum cert2427 (nat_lit
          49731450600393371413900) (nat_lit 4582520132029815348096) false false (@Arith.Scl.Pack.mul cert2427 (nat_lit
          497314506003933714139) false (nat_lit 99) (@Arith.Scl.Pack.ofLE cert2427 cert2435 cert2436 (nat_lit
          451942939174559946075) (nat_lit 45371566829373768064) (@Arith.Scl.Pack.scaleM cert2427 (1 : ℝ) (nat_lit
          354465050332988193) (nat_lit 1275) (@Arith.Scl.Pack.atomM (nat_lit 561712) (nat_lit 177232525166494097) cert2404
          (nat_lit 1) (1 : ℝ) cert2401 cert2430)) (@Arith.Scl.Pack.scaleP cert2427 cert223 (nat_lit 354465365854482563)
          (nat_lit 128) (@Arith.Scl.Pack.atomP (nat_lit 561712) (nat_lit 177232525166494097) cert2404 (nat_lit
          315521494369) cert223 cert2403 cert2428)) (@Arith.Scl.Pack.concludeLE (nat_lit 6124) (nat_lit 229783203125)
          cert2448 (nat_lit 762425469967475) cert2435 cert2436 (nat_lit 585947167970025) (nat_lit 58819698000000)
          (@Arith.Scl.Pack.scaleP cert2463 (1 : ℝ) (nat_lit 459566406251) (nat_lit 1275) (@Arith.Scl.Pack.atomP (nat_lit
          6124) (nat_lit 229783203125) cert2448 (nat_lit 1) (1 : ℝ) cert2445 cert2466)) (@Arith.Scl.Pack.scaleM cert2463
          cert223 (nat_lit 459528890625) (nat_lit 128) (@Arith.Scl.Pack.atomM (nat_lit 6124) (nat_lit 229783203125)
          cert2448 (nat_lit 37515625) cert223 cert2447 cert2464)) (nat_lit 0) cert528 false (@Arith.Scl.Pack.sum cert2463
          (nat_lit 644771668751475) (nat_lit 117653801216000) false false (@Arith.Scl.Pack.ofLE cert2463 cert2435 cert2471
          (nat_lit 585947167967475) (nat_lit 58824500784000) (@Arith.Scl.Pack.scaleM cert2463 (1 : ℝ) (nat_lit
          459566406249) (nat_lit 1275) (@Arith.Scl.Pack.atomM (nat_lit 6124) (nat_lit 229783203125) cert2448 (nat_lit 1) (1
          : ℝ) cert2445 cert2466)) (@Arith.Scl.Pack.scaleP cert2463 cert248 (nat_lit 459566412375) (nat_lit 128)
          (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125) cert2448 (nat_lit 6125) cert248 cert2446 cert2465))
          (@Arith.Scl.Pack.concludeLE (nat_lit 6124) (nat_lit 229783203125) cert2478 (nat_lit 762420660159503) cert2435
          cert2471 (nat_lit 585947175778125) (nat_lit 58824499999872) (@Arith.Scl.Pack.scaleP cert2487 (1 : ℝ) (nat_lit
          459566412375) (nat_lit 1275) (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125) cert2478 (nat_lit 6125)
          (1 : ℝ) cert2476 cert2489)) (@Arith.Scl.Pack.scaleM cert2487 cert248 (nat_lit 459566406249) (nat_lit 128)
          (@Arith.Scl.Pack.atomM (nat_lit 6124) (nat_lit 229783203125) cert2478 (nat_lit 1) cert248 cert2445 cert2492))
          (nat_lit 0) cert528 false (@Arith.Scl.Pack.sum cert2487 (nat_lit 644776462159375) (nat_lit 117644198000128) false
          false (@Arith.Scl.Pack.ofLE cert2487 cert2435 cert2495 (nat_lit 585947160159375) (nat_lit 58829302000000)
          (@Arith.Scl.Pack.scaleM cert2487 (1 : ℝ) (nat_lit 459566400125) (nat_lit 1275) (@Arith.Scl.Pack.atomM (nat_lit
          6124) (nat_lit 229783203125) cert2478 (nat_lit 6125) (1 : ℝ) cert2476 cert2489)) (@Arith.Scl.Pack.scaleP cert2487
          cert231 (nat_lit 459603921875) (nat_lit 128) (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125)
          cert2478 (nat_lit 37515625) cert231 cert2477 cert2488)) (@Arith.Scl.Pack.concludeLE (nat_lit 7660) (nat_lit
          3444624207828241) cert2509 (nat_lit 16720205904799261147) cert2435 cert2495 (nat_lit 8783791729962015825)
          (nat_lit 881823797203049088) (@Arith.Scl.Pack.scaleP cert2534 (1 : ℝ) (nat_lit 6889248415656483) (nat_lit 1275)
          (@Arith.Scl.Pack.atomP (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit 1) (1 : ℝ) cert2505 cert2538))
          (@Arith.Scl.Pack.scaleM cert2534 cert231 (nat_lit 6889248415648821) (nat_lit 128) (@Arith.Scl.Pack.atomM (nat_lit
          7660) (nat_lit 3444624207828241) cert2509 (nat_lit 7661) cert231 cert2506 cert2537)) (nat_lit 0) cert528 false
          (@Arith.Scl.Pack.sum cert2534 (nat_lit 5291115441584157696) (nat_lit 11429090463215103451) false false
          (@Arith.Scl.Pack.mul cert2534 (nat_lit 13778946462458744) false (nat_lit 383) (@Arith.Scl.Pack.ofLE cert2534 (1 :
          ℝ) cert205 (nat_lit 6889248415656481) (nat_lit 6889698046802263) cert2543 (@Arith.Scl.Pack.atomP (nat_lit 7660)
          (nat_lit 3444624207828241) cert2509 (nat_lit 449631145781) cert205 cert2508 cert2535) (@Arith.Scl.chainWW (1 : ℝ)
          cert232 cert205 cert570 cert574))) (@Arith.Scl.Pack.sum cert2534 (nat_lit 7020144143066392155) (nat_lit
          4408946320148711296) false false (@Arith.Scl.Pack.ofLE cert2534 cert2548 cert2549 (nat_lit 6138320338349924571)
          (nat_lit 881823804716467584) (@Arith.Scl.Pack.scaleM cert2534 (1 : ℝ) (nat_lit 6889248415656481) (nat_lit 891)
          cert2543) (@Arith.Scl.Pack.scaleP cert2534 cert229 (nat_lit 6889248474347403) (nat_lit 128)
          (@Arith.Scl.Pack.atomP (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit 58690921) cert229 cert2507
          cert2536)) (@Arith.Scl.Pack.concludeLE (nat_lit 5612) (nat_lit 176841881397) cert2560 (nat_lit 632032884830451)
          cert2548 cert2549 (nat_lit 315132232650345) (nat_lit 45271520919168) (@Arith.Scl.Pack.scaleP cert2578 (1 : ℝ)
          (nat_lit 353683762795) (nat_lit 891) (@Arith.Scl.Pack.atomP (nat_lit 5612) (nat_lit 176841881397) cert2560
          (nat_lit 1) (1 : ℝ) cert2557 cert2581)) (@Arith.Scl.Pack.scaleM cert2578 cert229 (nat_lit 353683757181) (nat_lit
          128) (@Arith.Scl.Pack.atomM (nat_lit 5612) (nat_lit 176841881397) cert2560 (nat_lit 5613) cert229 cert2558
          cert2580)) (nat_lit 0) cert528 false (@Arith.Scl.Pack.sum cert2578 (nat_lit 450958895776755) (nat_lit
          181073989053696) false false (@Arith.Scl.Pack.mul cert2578 (nat_lit 150319631925585) false (nat_lit 2)
          (@Arith.Scl.Pack.ofLE cert2578 cert2586 cert2587 (nat_lit 105044077549521) (nat_lit 45275554376064)
          (@Arith.Scl.Pack.scaleM cert2578 (1 : ℝ) (nat_lit 353683762793) (nat_lit 297) (@Arith.Scl.Pack.atomM (nat_lit
          5612) (nat_lit 176841881397) cert2560 (nat_lit 1) (1 : ℝ) cert2557 cert2581)) (@Arith.Scl.Pack.scaleP cert2578
          cert227 (nat_lit 353715268563) (nat_lit 128) (@Arith.Scl.Pack.atomP (nat_lit 5612) (nat_lit 176841881397)
          cert2560 (nat_lit 31505769) cert227 cert2559 cert2579)) (@Arith.Scl.Pack.concludeLE (nat_lit 5776) (nat_lit
          192800032433) cert2599 (nat_lit 785861475870938) cert2586 cert2587 (nat_lit 114523219265499) (nat_lit
          49352536465536) (@Arith.Scl.Pack.scaleP cert2614 (1 : ℝ) (nat_lit 385600064867) (nat_lit 297)
          (@Arith.Scl.Pack.atomP (nat_lit 5776) (nat_lit 192800032433) cert2599 (nat_lit 1) (1 : ℝ) cert2596 cert2617))
          (@Arith.Scl.Pack.scaleM cert2614 cert227 (nat_lit 385566691137) (nat_lit 128) (@Arith.Scl.Pack.atomM (nat_lit
          5776) (nat_lit 192800032433) cert2599 (nat_lit 33373729) cert227 cert2598 cert2615)) (nat_lit 1) cert528 false
          (@Arith.Scl.Pack.sum cert2614 (nat_lit 458092880491752) (nat_lit 327768595379186) false false
          (@Arith.Scl.Pack.mul cert2614 (nat_lit 771200135508) false (nat_lit 593) (@Arith.Scl.Pack.ofLE cert2614 (1 : ℝ)
          cert232 (nat_lit 385600064865) (nat_lit 385600070643) (@Arith.Scl.Pack.atomM (nat_lit 5776) (nat_lit
          192800032433) cert2599 (nat_lit 1) (1 : ℝ) cert2596 cert2617) (@Arith.Scl.Pack.atomP (nat_lit 5776) (nat_lit
          192800032433) cert2599 (nat_lit 5777) cert232 cert2597 cert2616) cert570)) (@Arith.Scl.Pack.ofLE cert2614 cert628
          cert629 (nat_lit 229046435098866) (nat_lit 98722160280320) (@Arith.Scl.Pack.scaleM cert2614 cert232 (nat_lit
          385600059089) (nat_lit 594) (@Arith.Scl.Pack.atomM (nat_lit 5776) (nat_lit 192800032433) cert2599 (nat_lit 5777)
          cert232 cert2597 cert2616)) (@Arith.Scl.Pack.scaleP cert2614 cert227 (nat_lit 385633438595) (nat_lit 256)
          (@Arith.Scl.Pack.atomP (nat_lit 5776) (nat_lit 192800032433) cert2599 (nat_lit 33373729) cert227 cert2598
          cert2615)) cert639))))) (@Arith.Scl.Pack.mul cert2578 (nat_lit 1414640539482) false (nat_lit 127)
          (@Arith.Scl.Pack.ofEqRev cert2578 cert646 cert229 (nat_lit 1060956771075) (nat_lit 353683768407)
          (@Arith.Scl.Pack.scaleM cert2578 cert227 (nat_lit 353652257025) (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 5612)
          (nat_lit 176841881397) cert2560 (nat_lit 31505769) cert227 cert2559 cert2579)) (@Arith.Scl.Pack.atomP (nat_lit
          5612) (nat_lit 176841881397) cert2560 (nat_lit 5613) cert229 cert2558 cert2580) cert651))))) (@Arith.Scl.Pack.mul
          cert2534 (nat_lit 34444893126161807) false (nat_lit 127) (@Arith.Scl.Pack.ofEqRev cert2534 cert659 cert231
          (nat_lit 27555644710497664) (nat_lit 6889248415664143) (@Arith.Scl.Pack.addM cert2534 cert658 cert229 (nat_lit
          20666396353532103) (nat_lit 6889248356965561) (@Arith.Scl.Pack.scaleM cert2534 cert205 (nat_lit 6888798784510701)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit 449631145781)
          cert205 cert2508 cert2535)) (@Arith.Scl.Pack.atomM (nat_lit 7660) (nat_lit 3444624207828241) cert2509 (nat_lit
          58690921) cert229 cert2507 cert2536)) (@Arith.Scl.Pack.atomP (nat_lit 7660) (nat_lit 3444624207828241) cert2509
          (nat_lit 7661) cert231 cert2506 cert2537) cert667)))))) (@Arith.Scl.Pack.mul cert2487 (nat_lit 919095296876)
          false (nat_lit 127) (@Arith.Scl.Pack.ofEqRev cert2487 cert231 cert248 (nat_lit 459528890625) (nat_lit
          459566406251) (@Arith.Scl.Pack.atomM (nat_lit 6124) (nat_lit 229783203125) cert2478 (nat_lit 37515625) cert231
          cert2477 cert2488) (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125) cert2478 (nat_lit 1) cert248
          cert2445 cert2492) cert675))))) (@Arith.Scl.Pack.mul cert2463 (nat_lit 919170322000) false (nat_lit 127)
          (@Arith.Scl.Pack.ofLE cert2463 cert248 cert223 (nat_lit 459566400125) (nat_lit 459603921875)
          (@Arith.Scl.Pack.atomM (nat_lit 6124) (nat_lit 229783203125) cert2448 (nat_lit 6125) cert248 cert2446 cert2465)
          (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125) cert2448 (nat_lit 37515625) cert223 cert2447
          cert2464) cert714)))))) (@Arith.Scl.Pack.mul cert2427 (nat_lit 35800938531482932407) false (nat_lit 127)
          (@Arith.Scl.Pack.ofEqRev cert2427 cert2669 cert2357 (nat_lit 35446473481149382500) (nat_lit 354465050333549907)
          (@Arith.Scl.Pack.scaleM cert2427 cert223 (nat_lit 354464734811493825) (nat_lit 100) (@Arith.Scl.Pack.atomM
          (nat_lit 561712) (nat_lit 177232525166494097) cert2404 (nat_lit 315521494369) cert223 cert2403 cert2428))
          (@Arith.Scl.Pack.atomP (nat_lit 561712) (nat_lit 177232525166494097) cert2404 (nat_lit 561713) cert2357 cert2402
          cert2429) ((cert912).2).1))))) (@Arith.Scl.Pack.sum cert2383 (nat_lit 17118279111947861772000) (nat_lit
          51354569622731838444832) false false (@Arith.Scl.Pack.mul cert2383 (nat_lit 534946222248370680375) false (nat_lit
          31) (@Arith.Scl.Pack.ofLE cert2383 (@Arith.Scl.RealTerm.zero) cert225 (nat_lit 0) (nat_lit 534946222248370680375)
          (@Arith.Scl.Pack.zeroM cert2383) (@Arith.Scl.Pack.atomP (nat_lit 127884) (nat_lit 267472065371886900625) cert2362
          (nat_lit 2091504596879125) cert225 cert2361 cert2384) (@Arith.Scl.chainWW (@Arith.Scl.RealTerm.zero) cert237
          cert225 cert721 cert850))) (@Arith.Scl.Pack.mul cert2383 (nat_lit 1604830300710369951401) false (nat_lit 31)
          (@Arith.Scl.Pack.ofEqRev cert2383 cert2685 cert2320 (nat_lit 1069886169966596150150) (nat_lit
          534944130743773801251) (@Arith.Scl.Pack.addM cert2383 cert2357 cert225 (nat_lit 534944130727419228025) (nat_lit
          534942039239176922125) (@Arith.Scl.Pack.atomM (nat_lit 127884) (nat_lit 267472065371886900625) cert2362 (nat_lit
          16354573225) cert2357 cert2360 cert2385) (@Arith.Scl.Pack.atomM (nat_lit 127884) (nat_lit 267472065371886900625)
          cert2362 (nat_lit 2091504596879125) cert225 cert2361 cert2384)) (@Arith.Scl.Pack.atomP (nat_lit 127884) (nat_lit
          267472065371886900625) cert2362 (nat_lit 1) cert2320 cert2358 cert2389) cert2701)))))) (@Arith.Scl.Pack.mul
          cert2339 (nat_lit 8340939219591664) false (nat_lit 31) (@Arith.Scl.Pack.ofLE cert2339 cert2320 cert215 (nat_lit
          4170461448806429) (nat_lit 4170477770785235) (@Arith.Scl.Pack.atomM (nat_lit 127756) (nat_lit 2085230724467093)
          cert2324 (nat_lit 127757) cert2320 cert2322 cert2341) (@Arith.Scl.Pack.atomP (nat_lit 127756) (nat_lit
          2085230724467093) cert2324 (nat_lit 16321851049) cert215 cert2323 cert2340) cert2710))))) (@Arith.Scl.Pack.mul
          cert2288 (nat_lit 683178303104841242403) true (nat_lit 29826) (@Arith.Scl.Pack.ofLT cert2288
          (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit 683178303104841242403) (@Arith.Scl.Pack.zeroM cert2288)
          cert2305 (@Arith.Scl.Rules.one_rule))))))))) (@Arith.Scl.Pack.mul cert2240 (nat_lit
          10889035741470030832303726963713346895923) true (nat_lit 18446744073709551614) (@Arith.Scl.Pack.ofLT cert2240
          (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit 10889035741470030832303726963713346895923)
          (@Arith.Scl.Pack.zeroM cert2240) cert2238 (@Arith.Scl.Rules.one_rule)))))))) (@Arith.Scl.Pack.sum cert2099
          (nat_lit 10219837676336216733176563795258332596618178905766095741208166718247709626415893437500000000) (nat_lit
          13626396038236254818234510566269984714462448777012884404532100381336267077356126551086860800) false false
          (@Arith.Scl.Pack.mul cert2099 (nat_lit
          39921240923188346613970952325227861705539761350648811489094401243155115728187083740234375) false (nat_lit 255)
          (@Arith.Scl.Pack.ofEq cert2099 cert1971 (@Arith.Scl.RealTerm.add cert1970 cert1969) (nat_lit
          13307027381090092595932139223337121134695725907334230357426923100245764407412242431640625) (nat_lit
          26614213542098254018038813101890740570844035443314581131667478142909351320774841308593750) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          1228728650417207381253625100027727519839366651128101806640625) cert1971 cert1986 cert2105) (@Arith.Scl.Pack.addP
          cert2099 cert1970 cert1969 (nat_lit
          13307027384879046876198119621994684773921233249664220151537043551333704988030242919921875) (nat_lit
          13307186157219207141840693479896055796922802193650360980130434591575646332744598388671875) (@Arith.Scl.Pack.atomP
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          3788954280265980397428834988808299961076364694082392931248573929489898681640625) cert1970 cert1990 cert2101)
          (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          158776129114545908554255330206011809868905062505522675783971490515274204254150390625) cert1969 cert1991
          cert2100)) (((((((((((((@Arith.Scl.Rules.mul_rules true cert151 cert1945)).2).2).2).2).2).2).2).2).2).2).1
          (@Arith.Scl.Pack.concludeLT (nat_lit 20) (nat_lit 441) cert2751 (nat_lit 5296) (@Arith.Scl.RealTerm.zero)
          cert1946 (nat_lit 0) (nat_lit 881) (@Arith.Scl.Pack.zeroP cert2760) (@Arith.Scl.Pack.atomM (nat_lit 20) (nat_lit
          441) cert2751 (nat_lit 1) cert1946 cert538 cert2763) (nat_lit 3) cert528 (@Arith.Scl.Pack.sum cert2760 (nat_lit
          903) (nat_lit 4393) true false (@Arith.Scl.Pack.ofLT cert2760 (@Arith.Scl.RealTerm.zero) cert165 (nat_lit 0)
          (nat_lit 903) (@Arith.Scl.Pack.zeroM cert2760) (@Arith.Scl.Pack.atomP (nat_lit 20) (nat_lit 441) cert2751
          (nat_lit 21) cert165 cert2750 cert2762) cert950) (@Arith.Scl.Pack.ofLE cert2760 cert165 cert1947 (nat_lit 861)
          (nat_lit 3532) (@Arith.Scl.Pack.atomM (nat_lit 20) (nat_lit 441) cert2751 (nat_lit 21) cert165 cert2750 cert2762)
          (@Arith.Scl.Pack.scaleP cert2760 cert1946 (nat_lit 883) (nat_lit 4) (@Arith.Scl.Pack.atomP (nat_lit 20) (nat_lit
          441) cert2751 (nat_lit 1) cert1946 cert538 cert2763)) (@xarg3))))))) (@Arith.Scl.Pack.mul cert2099 (nat_lit
          53228109524360370383728556899492127790868940535206579705203517114594793270922369340183050) false (nat_lit 255)
          (@Arith.Scl.Pack.ofLE cert2099 cert212 (@Arith.Scl.RealTerm.add cert1971 cert1082) (nat_lit
          13307027381090092595932139224565849785112933288189388232811837734500033444173231306640625) (nat_lit
          39921082143270277787796417674926278005756007247017191472391679380094759826749138033542425) (@Arith.Scl.Pack.atomM
          (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          398467224642812885585097614367112931640625) cert212 cert1982 cert2109) (@Arith.Scl.Pack.addP cert2099 cert1971
          cert1082 (nat_lit 13307027381090092595932139225794578435530140669841480557482378139924497709668446044921875)
          (nat_lit 26614054762180185191864278449131699570225866577175710914909301240170262117080691988620550)
          (@Arith.Scl.Pack.atomP (nat_lit 41904) (nat_lit
          6653513690545046297966069612282924892556466644293927728727325310042565529270172119140625) cert1992 (nat_lit
          1228728650417207381253625100027727519839366651128101806640625) cert1971 cert1986 cert2105)
          (@Arith.Scl.Pack.scaleP cert2099 cert232 (nat_lit
          13307027381090092595932139224565849785112933288587855457454650620085131058540345994310275) (nat_lit 2) cert2129))
          (@Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 2) cert165 cert1946 cert950 (@xarg3)))))))))
          cert528)) (@fun (xarg3 : (@Arith.Scl.RealTerm.lt cert1947 cert165)) => let cert3721 :=
          (@Arith.Scl.Pack.concludeLT (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          11112412126816023533959425274680649943162415257340197681774915137594531398237066479642889653151353792996513305993013816049070623991039034285211421810737152586659598759927992692450079256205498503)
          (@Arith.Scl.RealTerm.zero) cert113 (nat_lit 0) (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433626341720443275505026910916684805128634118186309)
          (@Arith.Scl.Pack.zeroP cert3451) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 9189411511754210631248840980203469565797747293) cert113 cert3310 cert3467) (nat_lit 0) cert528
          (@Arith.Scl.Pack.sum cert3451 (nat_lit
          8831556299116345920001092995864501219771543259095763782537419919455300169547472062374590520687646773495419731542640089617918353554189268909066542884644668728638830324198714942874396216832026481)
          (nat_lit
          2280855827699677613958332278816148723390871998244433899237495218139231228689594417268299132463707019501093574450373726431152270436849765376144878926092483858020768435729277749575683039373472022)
          true true (@Arith.Scl.Pack.sum cert3451 (nat_lit
          5685439480610351139215586973395707811393844332313846037964818204037621103195057481921331369714565636628162819231925190342974921213061749186040227654351976464922072333733374772397262153471667200)
          (nat_lit
          3146116818505994780785506022468793408377698926781917744572601715417679066352414580453259150973081136867256912310714899274943432341127519723026315230292692263716757990465340170477134063360359281)
          true false (@Arith.Scl.Pack.sum cert3451 (nat_lit
          1813518191374114943563620619614637615034802877840202786930803609515720365160212720112713807378124947252500083837490354872886804406055532292668773757726438401314103529030035826388399714019265536)
          (nat_lit
          3871921289236236195651966353781070196359041454473643251034014594521900738034844761808617562336440689375662735394434835470088116807006216893371453896625538063607968804703338946008862439452401664)
          true false (@Arith.Scl.Pack.sum cert3451 (nat_lit
          1809779490511702633509808022445907920892981851911672608931220065670756930599214995442695569421910833636479081385648246182489556752078143434289821084671219091532610897516063229472545185809779712)
          (nat_lit
          3738700862412310053812597168729694141821025928530177999583543844963434560997724670018237956214113616021002451842108690397247653977388858378952673055219309781492631513972596915854528209485824)
          true false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757665008598199915933603)
          true (nat_lit 126895103) (@Arith.Scl.Pack.ofLT cert3451 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757665008598199915933603)
          cert3469 cert3475 (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.mul cert3451 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757667436969436090576971)
          false (nat_lit 262143) (@Arith.Scl.Pack.ofEqRev cert3451 (@Arith.Scl.RealTerm.zero) cert237 (nat_lit 0) (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757667436969436090576971)
          cert3469 (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 2428371236174643369) cert237 cert3307 cert3472) cert720))) (@Arith.Scl.Pack.sum cert3451
          (nat_lit
          3679378194822002227880617599591490948055100118679828065855776832860928814174393585605682946143247485129294202000770231411335075967794508602642884938225947140057234751956812482404742751185100800)
          (nat_lit
          192543094414233967771348754189579248303941335793815185178237761660971923860451176202934616193193204246368533393664604058753040839211708290728568958399590923550734052746526463604119688267300864)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222051465561995094497135392593380611754188258625495893285141130355500901135376136798491227025530984860641306982867271062263910059431320103702597129648483741091800)
          false (nat_lit 128992255) (@Arith.Scl.Pack.ofEqRev cert3451 (1 : ℝ) cert232 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757665008598199915933601)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715661943944932121050283825158199)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 1) (1 : ℝ) cert3305 cert3474) cert3483 cert569)) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          188804393551821657717536157020849554161961809390773988978968964166464950857912464095894531764942210996802597424610189714388250212282312924824933660203605161968644153175113908119643968941457408)
          (nat_lit
          3738700862412310053812597168729694141979526403041196199268797494506973002538712107040084428250993249565935969054414344364790626929395365903635298195985761582089899571412555484475719325843456)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          1440463207640240918865479713599010880752272105337325965720893586475104910720157349364429716224229515051289348027116315569978715608843329809760541230801430984257844186211501374203826667339)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofEqRev cert3451 cert2669 cert2357 (nat_lit
          1426201195683406850361861102573278099754724856769629669030587709380975597972210706793732945427598773596039179145161856593642796374762269279354147856445207574920901891235562012790653174900)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570696770796630741455250168881954458976335919234081060530406393374356223409336942294975939361413173492439)
          (@Arith.Scl.Pack.scaleM cert3451 cert223 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877093809755979722107067937329454275987735960391791451618565936427963747622692793541478564452075749209018912355620127906531749)
          (nat_lit 100) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          319556768224535502627848296174579952108007454161894199556002356905868740841989653390577639908950738752652978072009401853)
          cert223 cert3318 cert3459)) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          131593046180173767181769636340946210843488913427569096770862242401193693678782537310930763213257558837) cert2357
          cert3316 cert3461) ((cert912).2).1)) (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222051465561996303759788827485651159648853355201740560242515869784761436410900619018318591418032568287864146387984494287858550916760117263027735996669650846247298)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofEqRev cert3451 cert788 cert207 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094448869516171178073193026046625147640176406699775406965048432677559360174477520785345607355567110496417661576271925335455)
          (nat_lit
          14262011956834068503618611025732780998756511221131188960853771758906332224389064442676758714811263260442611618816011067519855186587027810016767073205309404550152531318335093378920911843)
          (@Arith.Scl.Pack.negM cert3451 cert223 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094448869516171178073193026046625147640176406699775406965048432677559360174477520785345607355567110496417661576271925335455)
          cert3491) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          1209262653434892270547894664777019476442421872111580964360695572374212373202498302027424865933536376381235941250279688891992773653326495179004978241)
          cert207 cert3321 cert3456) (cert793).1))))) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          1110394198922491956484546864168832453860654550693230840375345672048595133566050753188510123185107233460167340829024285839486996412075724239931438277286380390201379500746418399376501649592761201)
          (nat_lit
          2035722619583502824300959158299960954517044376088686904197256043369083932786363827264749027787973903407089571481690613435456435929051795483094876953006311873515378489718921771100632413767598080)
          false false (@Arith.Scl.Pack.sum cert3451 (nat_lit
          1110394156136456085982341359186076665825348942769457882452296102167646250293221482555598212366202704474583991743443849532958766224523267713129430609861331653290405342737779296695164171607080960)
          (nat_lit
          42786035870502205504982755788035305607923772957923049569880948883272829270632911910818904528985583349085580436306528230187552456526802007667425048736910974158008639102681337477985680241)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222053349984058556063944741653865012637107351958157143679084022553116158192039890070744869446662182503291801767772151277345852870020324768820168280792151432850940)
          false (nat_lit 38928383) (@Arith.Scl.Pack.ofEqRev cert3451 cert232 cert205 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715654375570397896146116006709005)
          (nat_lit
          14262011956834068503618611027617203061008815377045357174706760013222645409197036513457375365707624351821671499255933896690072971148276338515746213897840304670393249770384646035426141935)
          cert3499 (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          1884422063461566809349060484400882919093332661250393942892197615257056663753272253642421131197642650494784904880215081942810589012233492105376047835510208333)
          cert205 cert3322 cert3455) cert573)) (@Arith.Scl.Pack.ofEqRev cert3451 cert1385 cert113 (nat_lit
          28524023913668137001364144762302524610376524390226752879575071789143516522686269340253726778535015661017181190693015464695122135873310574022704505270127047868600040457469269712271999346)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433644720543466783926289408598645212067765713680895)
          (@Arith.Scl.Pack.scaleM cert3451 cert1102 (nat_lit
          14262011956834068500682072381151262305188262195113376439787535894571758261343134670126863389267507830508590595346507732347561067936655287011352252635063523934300020228734634856135999673)
          (nat_lit 2) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          2936538644581518692358986372582920250518341199557554486603507900438314361183059857559808650267005033144869252716836146624178879319966191723859737436273963343779933929)
          cert1102 cert3323 cert3454)) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 9189411511754210631248840980203469565797747293) cert113 cert3310 cert3467) cert1414))
          (@Arith.Scl.Pack.sum cert3451 (nat_lit
          370131385378818695327447119704239720040281566924487621958770840651380021538774742331805557665197247986079242732368760349327517743761496979516314632390191612049263929178824581418634117820448768)
          (nat_lit
          1665591234204684128973512038595721234476762809164199282238485202717703911247589084932943470122776655421010328749321853086128918185290298503578562320616120261466114560540097189681998295947149312)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222051465561995094497135392593380611754188258625495893285141130355500901135376136798491227025530984860641306982867271062263904162444455639149766311227927054520256)
          false (nat_lit 12976127) (@Arith.Scl.Pack.ofEqRev cert3451 cert231 cert248 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131949132728797479392101302629725580263441)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757665008598201474256815)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 5896986860680365563705968474335670161) cert231 cert3309 cert3470) (@Arith.Scl.Pack.atomP
          (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 1558323213) cert248 cert3306 cert3473) cert675)) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          925328463447046738318617799187241794396199675315224038320943521414943868170039600269332354792382159448851843284584332388342581365979146570455974689160467219423194226494644734428695124447985664)
          (nat_lit
          740262770757637390654894239408479440080563133848975243917541681302760043077549484663611115330394495972158485464737520697786336819311151933122587631455653042042920334045452455253303171499163648)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          71310059784170342518093055123010638797351542410434301998326736713366565755982031024149295906481668449082179467140300433869223651768782380264434405175447346035981937485099155497594900763)
          false (nat_lit 12976127) (@Arith.Scl.Pack.ofEqRev cert3451 cert659 cert231 (nat_lit
          57048047827336274014474444097277857799804293842738005308020859619237253008035388453584118156031100761013780221526787668376793331115290946628903273214520643517141814256384588823343297000)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131960926702518840123228714566674251603763)
          (@Arith.Scl.Pack.addM cert3451 cert658 cert229 (nat_lit
          42786035870502205510855833071545076802257045275041708617714982525107940260088745883018940405580533072945380975913274902884363010476119586265948150036657379937778796678897651093217175807)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320639171360362955123177863263579363017577486937730126121193)
          (@Arith.Scl.Pack.scaleM cert3451 cert205 (nat_lit
          14262011956834068503618611023848358934085681758347236205904994175035980086696248627672980135193511024315126991971091634294787670158706528755316050012219126645926265559632550364405725269)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          1884422063461566809349060484400882919093332661250393942892197615257056663753272253642421131197642650494784904880215081942810589012233492105376047835510208333)
          cert205 cert3322 cert3455)) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 14320073272576008777166452078796740087521660469789812409) cert229 cert3311 cert3466))
          (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 5896986860680365563705968474335670161) cert231 cert3309 cert3470) cert667))
          (@Arith.Scl.Pack.mul cert3451 (nat_lit
          57048047827336274014474444102931123990188994270785186761223508376517250991786570282260711001802270752273596982454051061902775374850737595461649856679562119150097805296422203545873096466)
          false (nat_lit 12976127) (@Arith.Scl.Pack.ofEqRev cert3451 cert646 cert229 (nat_lit
          42786035870502205510855833077198342992641745703088890070917631282387938243839927711695533251351703064205197736840538296410345054182926088553542715947365951413141307543891944876167350455)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320667811506908107140732196167736956497752530258669705746011)
          (@Arith.Scl.Pack.scaleM cert3451 cert227 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765470115018060975362851180905315788650471047102514630648292055783485)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 22315302592516070784350226639241065187112655150377949907860150117) cert227 cert3312 cert3465))
          (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 14320073272576008777166452078796740087521660469789812409) cert229 cert3311 cert3466)
          cert651)))))) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          2252815571230985493077261923219562452126196260184932158948978520321703657613880626912446111736761083476126901088335858982531106868523707202123755028916290079574294751692530219599887961361789206)
          (nat_lit
          28040256468692120881070355596586271264675738059501740288516697817527571075713790355853020726945936024966673362037867448621163568326058174021123897176193778446473684036747529975795078011682816)
          true false (@Arith.Scl.Pack.sum cert3451 (nat_lit
          2213559183652232119321568516668714888209652652192931832886242800930954472714717165227308564548778363971534720734754856602157231801546038001245562104806079651161410964022633079295464328211166208)
          (nat_lit
          39256387578753373755693406550847563916543607992000326062735719390749184899163461685137547187982719504592180353581002380373875066977669200878192924110210428412883787669897140304423633150622998)
          false true (@Arith.Scl.Pack.sum cert3451 (nat_lit
          1843427798273413423994121396964475168169371085268444210927471960275427841648194517472859711027837856180668103452227224396933484306272304289364761955267598533397187312453382313586740626722354176)
          (nat_lit
          370131385378818695327447119704239720040281566924487621958770840655526631066522647754448853520940507790866617282527632205223747495273733711880800149538481117764223651569250765708723701488812032)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          12122710163308958228075819371872863847915161282541852186759995530009915835754646184980401087882982534858139358771485850674278490019151832710995120181420970995088826497089267108498662581034)
          false (nat_lit 152063) (@Arith.Scl.Pack.ofLE cert3451 cert628 cert629 (nat_lit
          8471635102359436691149454949285271912543065649211600234041690993912811772280305686915715583767637206712629151894426582702503610468173911579505492381287651098699088816350310792907985148970)
          (nat_lit
          3651075060949521536926364422587591935372095633330251952718304536097104063474340498064685504115345328145510206877059267971774879550977921131489627800133319896389737680738956315590677432064)
          (@Arith.Scl.Pack.scaleM cert3451 cert232 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715654375570397896146116006709005)
          (nat_lit 594) cert3499) (@Arith.Scl.Pack.scaleP cert3451 cert227 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765514745623246007504419881358594270780845272412815386548107776083719)
          (nat_lit 256) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 22315302592516070784350226639241065187112655150377949907860150117) cert227 cert3312 cert3465))
          cert639)) (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222051465561995094497135392593380611754188578182264117820643758203797075715328244805945388919730540862998212851608113051917300637071225270254082670174470282945844)
          false (nat_lit 12976127) (@Arith.Scl.Pack.ofLE cert3451 cert248 cert223 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757665008598198357610389)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094448869516171178073193026046625147640176406699775406965048432677559360174477520785345607355567110496417661576271925335455)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 1558323213) cert248 cert3306 cert3473) cert3491 cert714))) (@Arith.Scl.Pack.sum cert3451
          (nat_lit
          3738700862412310053812597168729694141821025928530177999583543844963434561024602883969817151101225479813918012731402042040279231229651955434137223912347090916079242088102566094054045399908352)
          (nat_lit
          35517686716341063701880809382117869774722582063470148063152175545785750338138858801167730036881494024778262340849600338333595835748017245444055700197863337496804545581794574210369587750714646)
          false true (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222051465561995094497135392593380611754188258625496098349639662301262674144590865463353968826614687188958966460841630075255678917624786981522278614548447067607116)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofLE cert3451 cert237 cert225 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757662580226963741290233)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312748151707069097123512223576902797064108355313849194758638312969407994544123723887909128821764616034321483326316883)
          cert3537 (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          205064498531945761773009214728664862741801083702328317659477974359012991768858193470662006951025723283410383281)
          cert225 cert3317 cert3460) cert850)) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          3738700862412310053812597168729694141821025928530177999648814126603197476474831980632696755427144063403204500841457031215053112094508516541126876287327610337765270013972455309368667343945728)
          (nat_lit
          31778985853928753648068212213388175632901556134939970063503361419182552861664026820535033281454349961375057840008143307118542723653508728902928823910535727159039275567822118901000920406768918)
          false true (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222051465561995094497135392593381109726918054179965780883641301702540795471675134311682445198297233986756092136509255423555658932573988077316390781061625432337524)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofLE cert3451 cert237 cert222 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757662580226963741290233)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690803849823924867217834241070736524790344903987065912436831685531741556435438645075619892423703902858329917558728200834661691047291)
          cert3537 (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          497972729795554469887598500171347039894336298997513191218172766249126114785153641984361291748873142671757801063192236461775113689)
          cert222 cert3319 cert3458) cert724)) (@Arith.Scl.Pack.mul cert3451 (nat_lit
          15889492926964376824034106106694087816450778067469985031751680709591276430832013410267516640727174980687528920004071653559271361826754364451464411955267863579519637783911059450500460203384459)
          true (nat_lit 1) (@Arith.Scl.Pack.ofLT cert3451 (@Arith.Scl.RealTerm.scale (nat_lit 65536) cert3304)
          (@Arith.Scl.RealTerm.add cert1102 cert1457) (nat_lit
          934675215303179774715210876625640934866984447114332754200564505519244499973880180044093812378608882975973484427741011452482108617625560608073460024379349457641729711071902301863866513817600)
          (nat_lit
          14954817711661197049318895230068446881583793620355652277551116204072031930858133230223422828348566097711555435576330642106789253209128803843390951930888514121877908072839157148636593689566859)
          (@Arith.Scl.Pack.scaleM cert3451 cert3304 (nat_lit
          14262011952257992167895673776636366804000617173985790316781074608142768859464724426942349432046644332519126654476028617133821237451561898926902161016530600855128932358885227994748939725)
          (nat_lit 65536) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          4576076335722937249096414193546631393710506373524802485986543888481918143622828318403923355549272591137484148358609083201929534708628970938499114803030825306123370205166993877)
          cert3304 cert3324 cert3453)) (@Arith.Scl.Pack.addP cert3451 cert1102 cert1457 (nat_lit
          14262011956834068506555149670314299689906234940279216940824218293686867234550150471003492111633627545628207895880517798637299573370327580259710011274995907382019495101282561543695867531)
          (nat_lit
          14954803449649240215250388674918776567284103714120711998334175379853738243990898680072951824856454464084009807368434761588990615909555433515810692220877239125970526053344055866075049993699328)
          (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          2936538644581518692358986372582920250518341199557554486603507900438314361183059857559808650267005033144869252716836146624178879319966191723859737436273963343779933929)
          cert1102 cert3323 cert3454) (@Arith.Scl.Pack.scaleP cert3451 (1 : ℝ) (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715658159757665008598199915933603)
          (nat_lit 1048576) cert3475)) ((((@Arith.Scl.Rules.log_rules true cert1102)).2).1 ((cert1107).1 (@hdn)
          cert1042))))))) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          9346752156030775134531492921824235354552564821325444998958859612408586402467433461076767531899244440247541658946055829841690131871722919997147808293063298922348833554806366219520900046913536)
          (nat_lit
          18693504312661345746538862674762035910123173238176295289557838205118984673246356894776253195046691584719131703091811618779473436454335254023976088883130479524124850481941163756274177964769280)
          false false (@Arith.Scl.Pack.sum cert3451 (nat_lit
          3738700862412310053812597168729694141821025928530177999583543844963434560997724670018237956203045203765420056173241670058092549452486305960142852522923937604127506078076397636986969165135872)
          (nat_lit
          5608051293618465080718895753094541212731538892795266999375315767445151841469708791058529575696199236482121602772814159783597582419236614037004955770139361318221327476729968582533930881777664)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          28524023913668137007237222051465561995094497135392593380611754188258625495893285141130355500816690092204437684427197800125828166599169204407828159507171154816646622299777203651328805276)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofLE cert3451 cert2320 cert215 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750366122404136038438778910580598360972766873695478556698968217600191588899569998922366427105753)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245648287219527467193832295508929271460538953554625057722729778281284901699523)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 84445283932360806834602184894069347886617738156974432986812115466570858095009675833488827849)
          cert2320 cert3315 cert3462) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 34774454035036873178804075293740328583923838966897965064769683084985765921) cert215 cert3313
          cert3464) cert2710)) (@Arith.Scl.Pack.mul cert3451 (nat_lit
          42786035870502205510855833077198342992641745703088890070917631282387938243634863213031994443482965366227124044592393186825543078760044967933692594681849375291605586828078983936568686537)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofEqRev cert3451 cert2685 cert2320 (nat_lit
          28524023913668137007237222051465561995094497135392593380611754188258625495688220642466816692947952394226363992144278236439043410219935796141187029740007544166874971068060709903163925086)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750535012972000760052448114950386499668540109171792505564941841831124730615760018274033404761451)
          (@Arith.Scl.Pack.addM cert3451 cert2357 cert225 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570433584704270393920886629609272566554648941407225922336864668889553836021979377220354077834986658374765)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747741578072033231988677558473339734382871711681790102002994013459276518140186171522187497750713982874916505550321)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          131593046180173767181769636340946210843488913427569096770862242401193693678782537310930763213257558837) cert2357
          cert3316 cert3461) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          205064498531945761773009214728664862741801083702328317659477974359012991768858193470662006951025723283410383281)
          cert225 cert3317 cert3460)) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 84445283932360806834602184894069347886617738156974432986812115466570858095009675833488827849)
          cert2320 cert3315 cert3462) cert2701))) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          5608051293618465080718895753094541212573038418182536604691771862938965052457813445160176315929024797964525742783175498609606807789299523681124221803998671632435983552599414981622324786757632)
          (nat_lit
          13085453019042880665819966921667494697550134819993758684866066342180019620788543449616076879117666786754605960308636120169866628665035730342851867079131807891688866929341748774651853178011648)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          42786035870502205510855833077198342991432483048877995336088347342979164523756511269837770965034674056736188833489803303601126158060451688240999006683339474734771603031916923382738683981)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofEqRev cert3451 cert926 cert212 (nat_lit
          28524023913668137007237222051465561993885234481181698645782470248849851775809868699272593214584106368613599748934091063323228347297724906978891937842118721513718199716921554373544126206)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688122589084555712240277897810762726781262107068841220753221053403314995369009194557775)
          (@Arith.Scl.Pack.addM cert3451 cert208 cert207 (nat_lit
          14262011956834068503618611025732780997547248566920294226024487819497558504305648000818996428494234252919412876523076599858222892577769849724596747137368694747551215705239451352633170845)
          (nat_lit
          14262011956834068503618611025732780996337985914261404419757982429352293271504220698453596786089872115694186872411014463465005454719955057254295190704750026766166984011682103020910955361)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          776002464281389274631754243640994569746181321956333435148986369090436165634207428075721583910934384817661020910608541959769146847282762757)
          cert208 cert3320 cert3457) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          1209262653434892270547894664777019476442421872111580964360695572374212373202498302027424865933536376381235941250279688891992773653326495179004978241)
          cert207 cert3321 cert3456)) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 54189838942199474785467490109235347626575936886191037562893645649986770809278624173) cert212
          cert3314 cert3463) cert951)) (@Arith.Scl.Pack.sum cert3451 (nat_lit
          5608051293618465080718895753094541212731538892896979194308335740809922218241992134658669613339600512661149570128678386640792505820412401095727665689389064027692341503830657846512148015087616)
          (nat_lit
          7477401725424415585101071168572953484818595927096779490557730601370097402546551314957407265778066274093456390179957733529074122844623329247124201389742743863996525425511090928139705162924032)
          false false (@Arith.Scl.Pack.mul cert3451 (nat_lit
          42786035870502205510855833077198342992641745703864892534701047827224138017593323781270367533413700200356670914678027241827335402072238167539426160349953186246432048826833021900269683953)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofEqRev cert3451 cert957 cert208 (nat_lit
          28524023913668137007237222051465561995094497135392593380113781458463071026005686640959008461006799077139285299974078310700697653343025149992960643577262449677663749202055276853070987594)
          (nat_lit
          14262011956834068503618611025732780997547248568472299154587266368761066991587637140311359072406901123217385614703948931126637748729213017546465516772690736568768299624777745047198696359)
          (@Arith.Scl.Pack.addM cert3451 cert222 cert215 (nat_lit
          14262011956834068503618611025732780997547248567696296689807904364333758278059044070393830710556231389070886054395339999243304205868337791651169840206156572986401956601816361738140819913)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245578738311457393447474687358341790803371105876691261792600238915114930167681)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          497972729795554469887598500171347039894336298997513191218172766249126114785153641984361291748873142671757801063192236461775113689)
          cert222 cert3319 cert3458) (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 34774454035036873178804075293740328583923838966897965064769683084985765921) cert215 cert3313
          cert3464)) (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          776002464281389274631754243640994569746181321956333435148986369090436165634207428075721583910934384817661020910608541959769146847282762757)
          cert208 cert3320 cert3457) cert973)) (@Arith.Scl.Pack.mul cert3451 (nat_lit
          57048047831912350350197381352027538183735625664495693134748310862503794880268488425883539320206194107768679734649335735542862875706659921624177561872426939880344584850395896363370553306)
          false (nat_lit 131071) (@Arith.Scl.Pack.ofLE cert3451 cert212 (@Arith.Scl.RealTerm.add cert3304 cert1082)
          (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688014209406671313290706962830544256086008955195068838678095266112015021827390637309429)
          (nat_lit
          42786035875078281846578770326294757186188377096799396444442433768374482132321845855318361569755626419754470327978022444835900045162403835615222366803588261785078472835374068972733243877)
          (@Arith.Scl.Pack.atomM (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit 54189838942199474785467490109235347626575936886191037562893645649986770809278624173) cert212
          cert3314 cert3463) (@Arith.Scl.Pack.addP cert3451 cert3304 cert1082 (nat_lit
          14262011961410144839341548274829195191093879961406803063830679580115856636428560714188006068854491043617671836750996913851039403855420968344160102893528830461190582971131968405082927479)
          (nat_lit
          28524023913668137007237222051465561995094497135392593380611754188258625495893285141130355500901135376136798491227025530984860641306982867271062263910059431323887889864242100567650316398)
          (@Arith.Scl.Pack.atomP (nat_lit 1558323212) (nat_lit
          7131005978417034251809305512866390498773624283848148345152938547064656373973321285282588875225283844034199622806756382746215160326745716817765565977514857829079878832504299099957966801)
          cert3325 (nat_lit
          4576076335722937249096414193546631393710506373524802485986543888481918143622828318403923355549272591137484148358609083201929534708628970938499114803030825306123370205166993877)
          cert3304 cert3324 cert3453) (@Arith.Scl.Pack.scaleP cert3451 cert232 (nat_lit
          14262011956834068503618611025732780997547248567696296690305877094129312747946642570565177750450567688068399245613512765492430320653491433635531131955029715661943944932121050283825158199)
          (nat_lit 2) cert3483)) (@Arith.Scl.Rules.compareLe true false false (nat_lit 0) (nat_lit 2) cert165 cert1102
          cert950 (@Arith.Scl.Pack.concludeLE (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit
          10175643362620426141906) cert165 (@Arith.Scl.RealTerm.scale (nat_lit 4) cert1102) (nat_lit 145366013403539510883)
          (nat_lit 581452837100803181444) cert3660 (@Arith.Scl.Pack.scaleM cert3661 cert1102 (nat_lit
          145363209275200795361) (nat_lit 4) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit 72683006647681947041) cert3609
          (nat_lit 2804020163098721) cert1102 cert3607 cert3657)) (nat_lit 1) cert528 true (@Arith.Scl.Pack.sum cert3661
          (nat_lit 5814640531814572560736) (nat_lit 4361002830805853581170) false true (@Arith.Scl.Pack.sum cert3661
          (nat_lit 2327662001710857985320) (nat_lit 3486978530103714575416) false false (@Arith.Scl.Pack.sum cert3661
          (nat_lit 1164733825682849509136) (nat_lit 1162928176028008476184) false false (@Arith.Scl.Pack.mul cert3661
          (nat_lit 291183456420712377284) false (nat_lit 3) (@Arith.Scl.Pack.ofLE cert3661 cert157 cert122 (nat_lit
          145365995879089589121) (nat_lit 145817460541622788163) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit
          72683006647681947041) cert3609 (nat_lit 17416274304961) cert157 cert3606 cert3658) (@Arith.Scl.Pack.atomP
          (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 451447246258894081) cert122 cert3608 cert3656)
          cert3232)) (@Arith.Scl.Pack.mul cert3661 (nat_lit 290732044007002119046) false (nat_lit 3)
          (@Arith.Scl.Pack.ofEqRev cert3661 cert3235 cert157 (nat_lit 145366013295363920003) (nat_lit
          145366030711638199043) (@Arith.Scl.Pack.negM cert3661 cert1946 (nat_lit 145366013295363920003)
          (@Arith.Scl.Pack.atomP (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 25921) cert1946 cert3602
          cert3670)) (@Arith.Scl.Pack.atomP (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 17416274304961)
          cert157 cert3606 cert3658) cert3239))) (@Arith.Scl.Pack.sum cert3661 (nat_lit 1742586370562035438748) (nat_lit
          1744392159541679136668) false false (@Arith.Scl.Pack.mul cert3661 (nat_lit 435646592640508859687) false (nat_lit
          3) (@Arith.Scl.Pack.ofEq cert3661 cert122 cert3242 (nat_lit 144914566049105000001) (nat_lit
          290732026591403859686) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit
          451447246258894081) cert122 cert3608 cert3656) (@Arith.Scl.Pack.addP cert3661 cert115 cert121 (nat_lit
          145366013295368067363) (nat_lit 145366013296035792323) (@Arith.Scl.Pack.atomP (nat_lit 160) (nat_lit
          72683006647681947041) cert3609 (nat_lit 4173281) cert115 cert3603 cert3669) (@Arith.Scl.Pack.atomP (nat_lit 160)
          (nat_lit 72683006647681947041) cert3609 (nat_lit 671898241) cert121 cert3604 cert3668)) cert3247))
          (@Arith.Scl.Pack.mul cert3661 (nat_lit 436098039885419784167) false (nat_lit 3) (@Arith.Scl.Pack.ofEq cert3661
          cert121 cert3252 (nat_lit 145366013294691995841) (nat_lit 290732026590727788326) (@Arith.Scl.Pack.atomM (nat_lit
          160) (nat_lit 72683006647681947041) cert3609 (nat_lit 671898241) cert121 cert3604 cert3668) (@Arith.Scl.Pack.addP
          cert3661 cert120 cert113 (nat_lit 145366013295363894083) (nat_lit 145366013295363894243) (@Arith.Scl.Pack.atomP
          (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 1) cert120 cert3600 cert3685)
          (@Arith.Scl.Pack.atomP (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 161) cert113 cert3601
          cert3684)) cert3257)))) (@Arith.Scl.Pack.sum cert3661 (nat_lit 2907342697635880203556) (nat_lit
          1453660133169973377614) false true (@Arith.Scl.Pack.sum cert3661 (nat_lit 1162928105930208685448) (nat_lit
          1744414591705671518108) false false (@Arith.Scl.Pack.mul cert3661 (nat_lit 290732026482552171362) false (nat_lit
          3) (@Arith.Scl.Pack.ofEq cert3661 cert120 cert3148 (nat_lit 145366013295363894081) (nat_lit
          145366013187188277281) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 1)
          cert120 cert3600 cert3685) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit
          108175616801) cert165 cert3605 cert3659) cert3152)) (@Arith.Scl.Pack.mul cert3661 (nat_lit 436103647926417879527)
          false (nat_lit 3) (@Arith.Scl.Pack.ofEq cert3661 cert113 cert1385 (nat_lit 145366013295363893921) (nat_lit
          290737634631053985606) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 161)
          cert113 cert3601 cert3684) (@Arith.Scl.Pack.scaleP cert3661 cert1102 (nat_lit 145368817315526992803) (nat_lit 2)
          (@Arith.Scl.Pack.atomP (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 2804020163098721) cert1102
          cert3607 cert3657)) cert1414))) (@Arith.Scl.Pack.sum cert3661 (nat_lit 726830066584978394087) (nat_lit
          726830066584994983527) true true (@Arith.Scl.Pack.ofLT cert3661 cert168 cert165 (nat_lit 581464053181438883204)
          (nat_lit 145366013403539510883) (@Arith.Scl.Pack.scaleM cert3661 cert115 (nat_lit 145366013295359720801) (nat_lit
          4) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit 72683006647681947041) cert3609 (nat_lit 4173281) cert115
          cert3603 cert3669)) cert3660 (@xarg2)) (@Arith.Scl.Pack.ofLT cert3661 cert1947 cert165 (nat_lit
          581464053181455472644) (nat_lit 145366013403539510883) (@Arith.Scl.Pack.scaleM cert3661 cert1946 (nat_lit
          145366013295363868161) (nat_lit 4) (@Arith.Scl.Pack.atomM (nat_lit 160) (nat_lit 72683006647681947041) cert3609
          (nat_lit 25921) cert1946 cert3602 cert3670)) cert3660 (@xarg3)))))))))))))));
        (@Arith.Scl.Pack.finish (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          255378271320687174490345076956733352931584931002190697132771042589393693089089764718293729262017148035479426662491282194040001652311123945963102112719832240)
          (@Arith.Scl.Pack.sum cert2978 (nat_lit
          203416661045432698146282417505774219092115049639556037040700026065026026985920137933978318859791922137638908410239561980363713566209174385961037773491391770)
          (nat_lit
          51961610275254476344062659450959133839469881362634660092071016524367666103169626784315410402225225897840518252251720213676288086101949560002064339228440470)
          true false (@Arith.Scl.Pack.sum cert2978 (nat_lit
          131156024090464958401959096515032610463290042640482960789939734816351947976230621912839465540608602971388715560213292272949603928247754246524326830207408666)
          (nat_lit
          72260636954967739744323320990741608628825006999073076250760291248674079009689516021138853319183319166250192850026269707414109637961420139436710943283983104)
          true false (@Arith.Scl.Pack.sum cert2978 (nat_lit
          42288926580063179585321783724692710044471207912732815427116101529645181200005532539131818767725526698530685186363657309114228461478639370169732443664665698)
          (nat_lit
          88867097510401778816637312790339900418818834727750145362823633286706766776225089373707646772883076272858030373849634963835375466769114876354594386542742968)
          true false (@Arith.Scl.Pack.sum cert2978 (nat_lit
          87535598985212645836607047774581231222030557727361058921969690558364115997325282394152040642948446393958946830128191065031873193570406392290754927883264)
          (nat_lit
          42201390981077966939485176676918128813249177355005454368194131839086817084008207256737666727082578252136726239533529118049196588285068963777441688736782434)
          false true (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897799246280369457934461056866122504136413944103743609828114551884352156408761517368726402136055188246347780754662384399969885761437044)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert2978 cert217 cert224 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858418079983742663602697479676438736029187839294161)
          (nat_lit
          170967966767993448899623140184728967230528433081378157560630870614647443538399884835316753898479350867984056071445582745083274985945663940697922142883)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 2123710719004041867767928407636748818147177681) cert217 cert2825 cert2994)
          (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          40252178707317637485685058962247885318477099035441333009563852376983915100518027381099291162691935671041) cert224
          cert2834 cert2985) cert755)) (@Arith.Scl.Pack.mul cert2978 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372778005986471843)
          true (nat_lit 246837) (@Arith.Scl.Pack.ofLT cert2978 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372778005986471843)
          cert2999 (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 1) (1 : ℝ) cert2818 cert3006) (@Arith.Scl.Rules.one_rule)))) (@Arith.Scl.Pack.sum cert2978
          (nat_lit
          43767799492606322918303523887290615611015278858528250586448187681014370451494911876310951644937732571755572145782186917008703386840671433454282291282688)
          (nat_lit
          88823329710909172493719009266452609803207819448891617112237185099025752405773594461831335821238138540286274801703852776918366763382274204921140104251460280)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372786930790200323)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2978 (@Arith.Scl.RealTerm.zero) cert237 (nat_lit 0) (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372786930790200323)
          cert2999 (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 8924803728481) cert237 cert2820 cert3004) cert720)) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          84402781962155933878970353353836257626498354710010908736388263678173634168016414513475333454165156504273452479067058236098393176576719202428430160676557752)
          (nat_lit
          4420547748753238614748655912616352176709464738880708375848921420852118237757179948356002367072982036012822322636794540819973586805555002492709943574902528)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897799246280369457934461056866082251957706626466257924769152303999033679309726076035716840407388923335289130495209719407880587389950804)
          false (nat_lit 246837) (@Arith.Scl.Pack.ofEqRev cert2978 (1 : ℝ) cert232 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372778005986471841)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604873035102581403478963)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 1) (1 : ℝ) cert2818 cert3006) cert3015 cert569)) (@Arith.Scl.Pack.mul cert2978 (nat_lit
          17267764643567338338861937158657625690271346636252767093159849300203586866238984173265634246378836078175087197799978675078021823459199228487148217089463)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2978 cert2669 cert2357 (nat_lit
          17096796676799344889962314018472896723040818203211641114306536067073114779138828297362011697171059341371125449014986096832782895735600921901295607576100)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233130472087100155875903622549207776736803961748784992578245238927723598306585852609513363)
          (@Arith.Scl.Pack.scaleM cert2978 cert223 (nat_lit
          170967966767993448899623140184728967230408182032116411143065360670731147791388282973620116971710593413711254490149860968327828957356009219012956075761)
          (nat_lit 100) (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          120251009009567710247872458231236784763716543219537891327424444708949204311806676237418647490363558993030396081)
          cert223 cert2835 cert2984)) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 1509702524003876386782894344738718945541545090530910600673680118751933807846623041521) cert2357
          cert2831 cert2988) ((cert912).2).1))))) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          25560397028018916785309219578038054055449713663807122968267258896650698409341436886781377643078265760845661822960911157305455447568000609076498527046955520)
          (nat_lit
          46700239926948822959014101412703554573375293335265953282493032352023380600348079134357475676105053405404531027065358550108654190393419530360212416237027584)
          false false (@Arith.Scl.Pack.sum cert2978 (nat_lit
          87535598985212645836607047774581231222030557717056501172896375362028740902989823752607407790217051922563752729554215589537750497094674851817966312920064)
          (nat_lit
          25472861429033704139472612530263472824227683106090066467094362521288669668438447063028770235288048708923098070231356941715917697070905934224680560734035456)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897799246280369457934461056866082251957706626466257924769152303999033622686680535359072514659099821154646631837879276073639913930909844)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2978 cert212 cert2817 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516783031798543639870912117240995252372356657188356899260311957205441)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654881991719201602541858825902274275180690919174379601973704403)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 56623064494377987508086453466415272208590416489473517694029266401) cert212 cert2828 cert2991)
          (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 18953701343182338164364234629709933086072801601595987232561) cert2817 cert2827 cert2992)
          (@Arith.Scl.Rules.L_neg true cert119))) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          87535598985212645837427827661361260431183327019041515127323178157735924423193250633607898328572401115819176863013649772199403730768521310749499093136896)
          (nat_lit
          25385325830048491493635184702602111563796499779071024951967039343130933744015253812395162336959476307807278893368343291943718293340137412913931061640898560)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897802452451802192423559309871168130918466106164678655954778098635287530852845985941858668659621147069422653920823314536370115230832566)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2978 cert788 cert207 (nat_lit
          170967966767993448899623140184728967230648684050135546563561105587193621360915716060059192754365442303129152898773474320802666252336736336999016867923)
          (nat_lit
          170967966767993448902829311617463456328661187117995371902545059091462333417182919227471660091620499555539506722373595101851254570977800033116213964643)
          (@Arith.Scl.Pack.negM cert2978 cert223 (nat_lit
          170967966767993448899623140184728967230648684050135546563561105587193621360915716060059192754365442303129152898773474320802666252336736336999016867923)
          cert3032) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          3206171432734489098132754076869393049231825962499948841030919710632005228582481697119303027911927457286006966131427255110227492801)
          cert207 cert2838 cert2981) (cert793).1)) (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935962150437654817284276705308614814069231937917900753866370462431758405377880016098630616372256301283390266276175807431550287447971617913942101844)
          false (nat_lit 74239) (@Arith.Scl.Pack.ofEqRev cert2978 cert232 cert205 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604819710453430569464721)
          (nat_lit
          170967995382444205917661136520579647583540798896791921900553137333469373829225880499258975753334238442863186571814508162866302682628261164483372637123)
          cert3037 cert3038 cert573)))) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          8490953101565626646150883634134379428536964098554480613770948410116787867590012904004324619117920118920580996281744261899686479125606887378514462792987648)
          (nat_lit
          38209286825383196312863217778569175144838329236711472668722083941906592732758066230353151056987133286483950030783614288208967711267812642981697953444039936)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897799246280369457934461056866082251957706626466257924769152303999033679309726076035716840407388923335289130415557571153647652805363764)
          false (nat_lit 24831) (@Arith.Scl.Pack.ofEqRev cert2978 cert231 cert248 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565167952724780869646815904481)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372778005989459283)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 79652121591908359170567361) cert231 cert2822 cert3002) (@Arith.Scl.Pack.atomP (nat_lit 2987440)
          (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 2987441) cert248 cert2819 cert3005) cert675)) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          21227380622251943020561450510300416287764401039602511441180187121673016997578040422344501818751293048642788038273083441588943987263611532896657316096030464)
          (nat_lit
          16981906203131253292301767268268758857073928197108961227541896820233575735180025808008649238235840237841161992510530846620023724004201110085040637348009472)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          854839747996614973444001711916092795093605067638632065124846453031290955121538354636940311644301427538772069840249816429967138662355490210078016917527)
          false (nat_lit 24831) (@Arith.Scl.Pack.ofEqRev cert2978 cert659 cert231 (nat_lit
          683871781228621524544378571731363827863076634597506086271533219902328570545386355120100656781263409680351866145788148785401811405387525523712859878324)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565327256967964686365157039203)
          (@Arith.Scl.Pack.addM cert2978 cert658 cert229 (nat_lit
          512903814460628075644755431546634860632548201556380107418219986773366185969234355603261001918225391821931662451326481378792577581193453174585800919683)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667406609233824194072349127058958641)
          (@Arith.Scl.Pack.scaleM cert2978 cert205 (nat_lit
          170967938153542691881585143848878286877516067185460035806073328924455395323078118534420333972741797273977220817108827126264192527064484391528600306561)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          28614450757018037996335850680353012365855665943047239904204506989253073880982419320890296220584442982877352840518301055077781888386477386165281)
          cert205 cert2840 cert2979)) (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 237956013780652300428878927513201) cert229 cert2823 cert3001)) (@Arith.Scl.Pack.atomP (nat_lit
          2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 79652121591908359170567361) cert231 cert2822 cert3002) cert667)) (@Arith.Scl.Pack.mul cert2978
          (nat_lit
          683871867071973795598492560738915868922113732164503915413252932515849538304607998067358619452152071433680814775714032160922347132901140064635979274646)
          false (nat_lit 24831) (@Arith.Scl.Pack.ofEqRev cert2978 cert646 cert229 (nat_lit
          512903900303980346698869420554186901691585299123377936559939699386887153728455998550518964589114053575260611081252364278401085747402466857751065289603)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667882521261385498673206884913985043)
          (@Arith.Scl.Pack.scaleM cert2978 cert227 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203693750788092800361915800822285917021763201)
          (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 710879551764885689045550492088964708641) cert227 cert2824 cert3000)) (@Arith.Scl.Pack.atomP
          (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 237956013780652300428878927513201) cert229 cert2823 cert3001) cert651))))))
          (@Arith.Scl.Pack.sum cert2978 (nat_lit
          51217557676554869460655702597699995721087497076443305752845356000051929193425171852531259361155653389302374607759119958315638200917324263317568613612958870)
          (nat_lit
          744052598699606883406956853259138118382384286191354339225660524315736909744454931784151041069572508538143644492600255360649885184625296684495725615481600)
          false false (@Arith.Scl.Pack.sum cert2978 (nat_lit
          50867415280614018877309274406601670704233188642049773573141040639882965433821246956097245619696471915563240164961002788455164476325736281546535211418604694)
          (nat_lit
          350142395940850583346428191098325016854308434393532179704315360168963759603924896434013741459181473739134442798117169860473724591587981771033402194354176)
          false false (@Arith.Scl.Pack.sum cert2978 (nat_lit
          42288926580063179585321783724692710044471207912722510869367028214448845824911197080490288630372453717280237383878051174971490919345278946646281137396145302)
          (nat_lit
          8578488700550839291987490681908960659761980729327262703774012425434119608910049875606956989324018198283002781082951613483673556980457334900254074022459392)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          145322771752794431564679669157019622145949168084957082025316248159618026889729199589313706633582315179657173140474402663132271200499240366482065764247922)
          false (nat_lit 290) (@Arith.Scl.Pack.ofLE cert2978 cert628 cert629 (nat_lit
          101554972260188108646376145269729006534933889226428831438868060478603656438234287713002754988644582607901600994510230580871757077262908009337758262044274)
          (nat_lit
          43767799492606322918303523887290615611015278858528250586448187681014370451494911876310951644937732571755572145964172082260514123236332357144307502203648)
          (@Arith.Scl.Pack.scaleM cert2978 cert232 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604819710453430569464721)
          (nat_lit 594) cert3037) (@Arith.Scl.Pack.scaleP cert2978 cert227 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203695172547196330133293891923270094951180483)
          (nat_lit 256) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 710879551764885689045550492088964708641) cert227 cert2824 cert3000)) cert639))
          (@Arith.Scl.Pack.sum cert2978 (nat_lit
          8490953101565626646150883634134379428539950171610206199151823578999585939429265513205552184035362722731593622923215045284016036901570965543804168748909568)
          (nat_lit
          87535598985212645836607047774581231222030557717056504622188846434533669480784362401404805288655475551409158159736568199657520078886369356449905273549824)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897799246280369457934461177117091261525416874338716156005937067715576898847617403460161549356593235141965367913857183109115005000352324)
          false (nat_lit 24831) (@Arith.Scl.Pack.ofLE cert2978 cert248 cert223 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372778005983484401)
          (nat_lit
          170967966767993448899623140184728967230648684050135546563561105587193621360915716060059192754365442303129152898773474320802666252336736336999016867923)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 2987441) cert248 cert2819 cert3005) cert3032 cert714)) (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897799246280369457934461056866082251971180425181384897146409313915630487520658810451372692024061470969529912187808149880298632442474804)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert2978 cert237 cert225 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604846372769081182743361)
          (nat_lit
          170967966767993448899623140184728967230528433041125992327111948255934761833161916113647865795772433514271820367009301885346940203303507529551259731443)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 8924803728481) cert237 cert2820 cert3004) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          13473798715126972377257009916596808210932734415655851616672547634240781692598457134751545273259601) cert225
          cert2833 cert2986) cert850)))) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          131303398477818968754910571661871938799232040100890930221366892836783319770389868056258306185525931714131350112962959334301903703073595501577869506377472)
          (nat_lit
          218838997463031614591517619436453078055076394292641249482948467332180439833535028377755435273655542025003092685154210526171820888514386269455532687976704)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          512903900303980346698869420554187260934500156644105196177214425143684842853085422094759008537210670758325586378761559899616811340131232428038552759287)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert2978 cert224 cert727 (nat_lit
          170967966767993448899623140184728967230528433000873800145995595643277325613904114198362555827596684848856351317477752544047220223747081615314050800801)
          (nat_lit
          341935933535986897799246280369458293703971723643231396031218829500407517239181307896396452709613985909469235061283807355569591116384150812724501958486)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          40252178707317637485685058962247885318477099035441333009563852376983915100518027381099291162691935671041) cert224
          cert2834 cert2985) (@Arith.Scl.Pack.addP cert2978 cert223 cert222 (nat_lit
          170967966767993448899623140184728967230648684050135546563561105587193621360915716060059192754365442303129152898773474320802666252336736336999016867923)
          (nat_lit
          170967966767993448899623140184729326473323039593095849467657723913213895878265591836337259955248543606340082162510333034766924864047414475725485090563)
          cert3032 (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          359242794606551969870614344490784251511302113592319497605092210525747919878468048665390201677259201041697719498618721)
          cert222 cert2836 cert2983)) cert749)) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          87535598985212645836607047774581231222030557717056501172896375362028740902989780448157412755713705706495552337912308396046304644908569144818935085609984)
          (nat_lit
          131303398477818968754910571661871846833045836575584748310052091970151698930545247929598022517941836318507540347241902130125516243605817124636597602366720)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535986897799246280369457934461056866082251957706626466257924769152303829875614893577006662915998251319969954672055877519174098221948965178164)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert2978 cert2320 cert215 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151830358775238713968638713117573533354445541002819875591199409520340202001)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038024202880677786615509131053057643582898812428624976163)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 169158064416149069379145302630161107222103562427729255173368485646269841) cert2320 cert2829
          cert2990) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 6344460474092153841486487810038736526034422638504321) cert215 cert2826 cert2993) cert2710))
          (@Arith.Scl.Pack.mul cert2978 (nat_lit
          512903900303980346698869420554186901691585299123377923086140984258405073947442374724992275460710298119170079481413680195802797826585223143111709384245)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2978 cert2685 cert2320 (nat_lit
          341935933535986897799246280369457934461056866082251944232827751129442689371290206050088204448602901115447245625844790447675122492483676996620076642562)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576152168674904071012107397003722833855568889748127675334101546146491632741683)
          (@Arith.Scl.Pack.addM cert2978 cert2357 cert225 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233127452682052148123130056760518299298912878658603930757043891567486094438970159363430321)
          (nat_lit
          170967966767993448899623140184728967230528433041125965379514518001990007319142082920031443930303602202568587021914033403783555006389238026460713212241)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 1509702524003876386782894344738718945541545090530910600673680118751933807846623041521) cert2357
          cert2831 cert2988) (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          13473798715126972377257009916596808210932734415655851616672547634240781692598457134751545273259601) cert225
          cert2833 cert2986)) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 169158064416149069379145302630161107222103562427729255173368485646269841) cert2320 cert2829
          cert2990) cert2701))))) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          350142395940848131314121669194304275120754738670780862642634799086979393279750131317640117212577077176914432355553844942094230784386915983449924072738304)
          (nat_lit
          393910202758758752092835184064833843261629547520573476583025725228757516464704800466510923856995431361229212137046410418555654400238380701045801542743296)
          false false (@Arith.Scl.Pack.sum cert2978 (nat_lit
          131303398477818968754089791500348354312002642335813262231248608846134094682898566808342861803462414939135725756405125442484587890095792066541760180778240)
          (nat_lit
          218838997463029162560031877693955920808752096334967600411386190240845298596851564509297255409114662237778706599148719499609642894291123916908163891960064)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          512903900303980346695663248048235759031260321624270555590814878305211307355072526595089303919775058355998928735957521259705421445686687759928750706165)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2978 cert926 cert212 (nat_lit
          341935933535986897796040107863506791800731888583144576737501645176248922778920527078193025992242662510070638588029438342931583424350841464228734967922)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516896277927532395845928290147928082916773838021335846295700015738243)
          (@Arith.Scl.Pack.addM cert2978 cert208 cert207 (nat_lit
          170967966767993448899623139111512313668336209618887990933420238009786487043799447271985376357787126348769737921479698155652342785635895941332975988881)
          (nat_lit
          170967966767993448896416968751994478132395678964256585804081407166462435735121079806207649634455536161300900666549740187279240638714945522895758979041)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          1073216653562192223422237987919892995119175897532352552244854278505250891509650465772981969488912904819210476836673010482961)
          cert208 cert2837 cert2982) (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          3206171432734489098132754076869393049231825962499948841030919710632005228582481697119303027911927457286006966131427255110227492801)
          cert207 cert2838 cert2981)) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 56623064494377987508086453466415272208590416489473517694029266401) cert212 cert2828 cert2991)
          cert951)) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          131303398477818968754910571936615218178811626494373389789564980152783754229425909369824163328551529726087865419818103179755305045967879024268501190513920)
          (nat_lit
          87535598985210193805121305757340702629940469840594210621821210088061544367425655139473092080563132511690841179330616319854337848323244892639662701446144)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          512903900303980346698869421627403196010982915993646053865488203721811539958694958475875638002154412992530724296164465545919160335812027438548832775445)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert2978 cert957 cert208 (nat_lit
          341935933535986897799246280369457575218262259530282087092281975473673257850190406714181704633865503624460054828720828412441007911755177823869835820642)
          (nat_lit
          170967966767993448899623141257945620792720656463363966773206228248138282108504551761693933368288909368070669467443637133478152424056849614678996954803)
          (@Arith.Scl.Pack.addM cert2978 cert222 cert215 (nat_lit
          170967966767993448899623140184728607987733826489156108238968742344710873274038407197342049770827492110500325226413002254363570345645331080286487853121)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038011513959729602307826158077437566109846743583347967521)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          359242794606551969870614344490784251511302113592319497605092210525747919878468048665390201677259201041697719498618721)
          cert222 cert2836 cert2983) (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 6344460474092153841486487810038736526034422638504321) cert215 cert2826 cert2993))
          (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          1073216653562192223422237987919892995119175897532352552244854278505250891509650465772981969488912904819210476836673010482961)
          cert208 cert2837 cert2982) cert973)) (@Arith.Scl.Pack.mul cert2978 (nat_lit
          341935933535977319551255100614612119648204960314821135241489101906490407685256465388566765939699736373792348356760219999431007220012675361873682427524)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert2978 cert206 cert223 (nat_lit
          170967966767983870651631960429883152417556276264685588677927996319296786324340749328507573185334294070663195457986745678628340967675939024874665559601)
          (nat_lit
          170967966767993448899623140184728967230648684050135546563561105587193621360915716060059192754365442303129152898773474320802666252336736336999016867923)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          9578247991179754845814812972156776440390175385236809665598251811250188332081677703723787757008236474921965936906637170433753131320912241)
          cert206 cert2839 cert2980) cert3032 cert1077)))) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          131303398477818968754910571661871846833045836575584751759344563043043111483854268330998721675587475012308326717370638578340793224416281903251304769783552)
          (nat_lit
          262606804280939783337924612402961996428583710944988724823681162185714404980850532135512202181407956348920885419675771840214861175822098797794496772959744)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          512903900303980346698869420554186901691585299123377936559939699386887154233805735667963756545263574266829401239729056946643723532876101184575409256967)
          false (nat_lit 255) (@Arith.Scl.Pack.ofLE cert2978 cert2817 cert1888 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654844084316515237865530097433014855314518773571176409999239281)
          (nat_lit
          341935933535986897799246280369457934461056866082251957706626466257924769657653736151124101701179257751591535709631623931788409014102530008165410017686)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 18953701343182338164364234629709933086072801601595987232561) cert2817 cert2827 cert2992)
          (@Arith.Scl.Pack.addP cert2978 cert211 cert1517 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962385081501736634284446838141239893171332015169956287223161409229494905584006538723)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604873035102581403478963)
          (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 505349737117444791975103222034751128320708288642657913804383122127578020066881) cert211
          cert2830 cert2989) (@Arith.Scl.Pack.scaleP cert2978 cert232 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858420203694461667644565247604873035102581403478963)
          (nat_lit 1) cert3015)) (@Arith.Scl.Rules.compareLe true true false (nat_lit 0) (nat_lit 1) cert120 cert113
          (@Arith.Scl.Pack.concludeLT (nat_lit 4) (nat_lit 5) cert3118 (nat_lit 9) (@Arith.Scl.RealTerm.zero) cert3121
          (nat_lit 0) (nat_lit 11) cert3124 (@Arith.Scl.Pack.negM cert3123 cert120 (nat_lit 11) (@Arith.Scl.Pack.atomP
          (nat_lit 4) (nat_lit 5) cert3118 (nat_lit 1) cert120 cert3117 cert3125)) (nat_lit 0) cert528
          (@Arith.Scl.Pack.ofLT cert3123 cert120 (@Arith.Scl.RealTerm.zero) (nat_lit 9) (nat_lit 0) (@Arith.Scl.Pack.atomM
          (nat_lit 4) (nat_lit 5) cert3118 (nat_lit 1) cert120 cert3117 cert3125) cert3124 (@Arith.Scl.Pack.concludeLT
          (nat_lit 8) (nat_lit 81) cert3133 (nat_lit 485) cert120 (@Arith.Scl.RealTerm.zero) (nat_lit 163) (nat_lit 0)
          (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit 81) cert3133 (nat_lit 1) cert120 cert3131 cert3142) cert3145 (nat_lit
          0) cert528 (@Arith.Scl.Pack.sum cert3144 (nat_lit 171) (nat_lit 314) true false (@Arith.Scl.Pack.ofLT cert3144
          (@Arith.Scl.RealTerm.zero) cert165 (nat_lit 0) (nat_lit 171) cert3145 (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit
          81) cert3133 (nat_lit 9) cert165 cert3132 cert3141) cert950) (@Arith.Scl.Pack.ofEq cert3144 cert120 cert3148
          (nat_lit 161) (nat_lit 153) (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit 81) cert3133 (nat_lit 1) cert120 cert3131
          cert3142) (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit 81) cert3133 (nat_lit 9) cert165 cert3132 cert3141)
          cert3152))))) (@Arith.Scl.Pack.concludeLE (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          4962570825265793874) cert3121 cert1912 (nat_lit 91899459727144321) (nat_lit 183798919454288402) cert3224
          (@Arith.Scl.Pack.scaleM cert3225 cert113 (nat_lit 91899459727144201) (nat_lit 2) (@Arith.Scl.Pack.atomM (nat_lit
          120) (nat_lit 45949729863572161) cert3175 (nat_lit 121) cert113 cert3168 cert3222)) (nat_lit 1) cert528 true
          (@Arith.Scl.Pack.sum cert3225 (nat_lit 2573184873224621348) (nat_lit 2389385952041172526) false true
          (@Arith.Scl.Pack.sum cert3225 (nat_lit 736702123437980656) (nat_lit 1836482749786640692) false false
          (@Arith.Scl.Pack.mul cert3225 (nat_lit 184175530859495164) false (nat_lit 3) (@Arith.Scl.Pack.ofLE cert3225
          cert157 cert122 (nat_lit 91896321298767601) (nat_lit 92279209560727563) (@Arith.Scl.Pack.atomM (nat_lit 120)
          (nat_lit 45949729863572161) cert3175 (nat_lit 3138428376721) cert157 cert3173 cert3217) (@Arith.Scl.Pack.atomP
          (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 379749833583241) cert122 cert3174 cert3216)
          cert3232)) (@Arith.Scl.Pack.sum cert3225 (nat_lit 735208231530720024) (nat_lit 1101274518255920668) false false
          (@Arith.Scl.Pack.mul cert3225 (nat_lit 183802057882680006) false (nat_lit 3) (@Arith.Scl.Pack.ofEqRev cert3225
          cert3235 cert157 (nat_lit 91899459727158963) (nat_lit 91902598155521043) (@Arith.Scl.Pack.negM cert3225 cert1946
          (nat_lit 91899459727158963) (@Arith.Scl.Pack.atomP (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          14641) cert1946 cert3169 cert3221)) (@Arith.Scl.Pack.atomP (nat_lit 120) (nat_lit 45949729863572161) cert3175
          (nat_lit 3138428376721) cert157 cert3173 cert3217) cert3239)) (@Arith.Scl.Pack.mul cert3225 (nat_lit
          275318629563980167) false (nat_lit 3) (@Arith.Scl.Pack.ofEq cert3225 cert122 cert3242 (nat_lit 91519709893561081)
          (nat_lit 183798919670419086) (@Arith.Scl.Pack.atomM (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          379749833583241) cert122 cert3174 cert3216) (@Arith.Scl.Pack.addP cert3225 cert115 cert121 (nat_lit
          91899459728915883) (nat_lit 91899459941503203) (@Arith.Scl.Pack.atomP (nat_lit 120) (nat_lit 45949729863572161)
          cert3175 (nat_lit 1771561) cert115 cert3170 cert3220) (@Arith.Scl.Pack.atomP (nat_lit 120) (nat_lit
          45949729863572161) cert3175 (nat_lit 214358881) cert121 cert3171 cert3219)) cert3247)))) (@Arith.Scl.Pack.sum
          cert3225 (nat_lit 1470391302902024912) (nat_lit 918994649139147614) false true (@Arith.Scl.Pack.sum cert3225
          (nat_lit 1102793515868296828) (nat_lit 367597787033728084) false false (@Arith.Scl.Pack.mul cert3225 (nat_lit
          275698378967074207) false (nat_lit 3) (@Arith.Scl.Pack.ofEq cert3225 cert121 cert3252 (nat_lit 91899459512785441)
          (nat_lit 183798919454288766) (@Arith.Scl.Pack.atomM (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          214358881) cert121 cert3171 cert3219) (@Arith.Scl.Pack.addP cert3225 cert120 cert113 (nat_lit 91899459727144323)
          (nat_lit 91899459727144443) (@Arith.Scl.Pack.atomP (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit 1)
          cert120 cert3167 cert3223) (@Arith.Scl.Pack.atomP (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          121) cert113 cert3168 cert3222)) cert3257)) (@Arith.Scl.Pack.mul cert3225 (nat_lit 183798893516864042) false
          (nat_lit 1) (@Arith.Scl.Pack.ofEq cert3225 cert120 cert3148 (nat_lit 91899459727144321) (nat_lit
          91899433789719721) cert3224 (@Arith.Scl.Pack.atomM (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          25937424601) cert165 cert3172 cert3218) cert3152))) (@Arith.Scl.Pack.sum cert3225 (nat_lit 459497324566059967)
          (nat_lit 459497324573087647) true true (@Arith.Scl.Pack.ofLT cert3225 cert168 cert165 (nat_lit
          367597838901491044) (nat_lit 91899485664568923) (@Arith.Scl.Pack.scaleM cert3225 cert115 (nat_lit
          91899459725372761) (nat_lit 4) (@Arith.Scl.Pack.atomM (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          1771561) cert115 cert3170 cert3220)) cert3266 (@xarg2)) (@Arith.Scl.Pack.ofLT cert3225 cert1947 cert165 (nat_lit
          367597838908518724) (nat_lit 91899485664568923) (@Arith.Scl.Pack.scaleM cert3225 cert1946 (nat_lit
          91899459727129681) (nat_lit 4) (@Arith.Scl.Pack.atomM (nat_lit 120) (nat_lit 45949729863572161) cert3175 (nat_lit
          14641) cert1946 cert3169 cert3221)) cert3266 (@xarg3))))))))) (@Arith.Scl.Pack.sum cert2978 (nat_lit
          131303398477818968754910571661871846833045836575584751759345717640730922467221265538493008178502712094596712250237825411203389781619322900132830992406272)
          (nat_lit
          131303405803120814583014040741090149595537874369403973064335444544983482513629266597019194002905244254324173169437946429011471394202775897661665780553472)
          false false (@Arith.Scl.Pack.mul cert2978 (nat_lit
          512903900303980346698869420554186901691585299123377936559944209534105165887583068509738313197276219119518407227491505512513241334450480078643871064087)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert2978 cert211 cert1858 (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384070802262399394862887934795823669075373753379001907333800463250650427966404961)
          (nat_lit
          341935933535986897799246280369457934461056866082251957706630976405142781816780806110343450309341423295849331853738126510605907533987229428215904659126)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 505349737117444791975103222034751128320708288642657913804383122127578020066881) cert211
          cert2830 cert2989) (@Arith.Scl.Pack.addP cert2978 cert210 cert217 (nat_lit
          170967966767993448899623140184728967230528433041125978853317743276180397240628806593503795446303405437427004448557454824172892000733219901391771009603)
          (nat_lit
          170967966767993448899623140184728967230528433041125978853313233128962384576151999516839654863038017858422327405180671686433015533254009526824133649523)
          (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 4510147218012664476807076664140583265387579006800754095787179607644395886847123385784537761)
          cert210 cert2832 cert2987) (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 2123710719004041867767928407636748818147177681) cert217 cert2825 cert2994)) (@cert1869
          cert3721))) (@Arith.Scl.Pack.mul cert2978 (nat_lit
          512903928918440681964898596644883396857569821755484269782560330253841728568864322644606226573848610368453801443116978238326060133604593350240881955287)
          false (nat_lit 255) (@Arith.Scl.Pack.ofEq cert2978 cert210 cert1092 (nat_lit
          170967966767993448899623140184728967230528433041125978853308722981744371911675192440175514279772630279413402940365880464957603208959525654620201934081)
          (nat_lit
          341935962150447233065275456460154429627041388714358290929251607272097356657189130204430712294075980089040398502751097773368456924645067695620680021206)
          (@Arith.Scl.Pack.atomM (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit 4510147218012664476807076664140583265387579006800754095787179607644395886847123385784537761)
          cert210 cert2832 cert2987) (@Arith.Scl.Pack.addP cert2978 cert206 cert205 (nat_lit
          170967966768003027147614319939574782043500589817566369028698469938627982827963249705171736540741741646177211930936589610502154242016806531137307384083)
          (nat_lit
          170967995382444205917661136520579647583540798896791921900553137333469373829225880499258975753334238442863186571814508162866302682628261164483372637123)
          (@Arith.Scl.Pack.atomP (nat_lit 2987440) (nat_lit
          85483983383996724449811570092364483615264216520562989426656616564481192288075999758419827431519008929210101847230833822282623802423186389002993235921)
          cert2841 (nat_lit
          9578247991179754845814812972156776440390175385236809665598251811250188332081677703723787757008236474921965936906637170433753131320912241)
          cert206 cert2839 cert2980) cert3038) (@cert1098 (@Arith.Scl.Pack.concludeLT (nat_lit 12) (nat_lit 169) cert1022
          (nat_lit 1378) (@Arith.Scl.RealTerm.zero) cert87 (nat_lit 0) (nat_lit 325) cert1034 cert1046 (nat_lit 1) cert528
          (@Arith.Scl.Pack.sum cert1033 (nat_lit 339) (nat_lit 1039) true false (@Arith.Scl.Pack.ofLT cert1033
          (@Arith.Scl.RealTerm.zero) cert88 (nat_lit 0) (nat_lit 339) cert1038 cert1048 (@Arith.Scl.RealTerm.notLe cert88
          (@Arith.Scl.RealTerm.zero) (@Arith.Scl.revLe cert3732 cert113 (@Arith.Scl.RealTerm.zero) (@Arith.Scl.skipGuard
          cert3732 (@Arith.Scl.RealTerm.le (@Arith.Scl.RealTerm.zero) cert216) (@Arith.Scl.RealTerm.le cert113
          (@Arith.Scl.RealTerm.zero)) (((cert1018).2).2).1 (@hdn)) cert3721))) (@Arith.Scl.Pack.ofEq cert1033 cert88
          cert1045 (nat_lit 337) (nat_lit 702) cert1037 (@Arith.Scl.Pack.scaleP cert1033 cert87 (nat_lit 351) (nat_lit 2)
          cert1039) cert1052))))))))))) cert528))))))))
  have hus := (hu i).bound.small_int_nonneg (qne i)
  have hvl := (hv i).bound.int_low (qne i) (by exact (
      let cert11 := (@_root_.LE.le ℝ (@_root_.Real.instLE) (1 : ℝ) (@S));
      let cert40 := (@Arith.Scl.Rules.L true (1000 : ℝ));
      let cert42 := (@Arith.Scl.Rules.L true (@D));
      let cert44 := (@Arith.Scl.Pack.Slots.nil (nat_lit 40134246400));
      let cert45 := (@Arith.Scl.Pack.Slots.cons (nat_lit 40134246400) (nat_lit 1) (1 : ℝ) cert44);
      let cert46 := (@Arith.Scl.Pack.Slots.cons (nat_lit 40134246400) (nat_lit 40134246401) cert42 cert45);
      let cert47 := (@Arith.Scl.Pack.Slots.cons (nat_lit 40134246400) (nat_lit 1610757734176181452801) cert40 cert46);
      let cert89 := (@Arith.Scl.Pack.Env.mk (nat_lit 40134246400) (nat_lit 64646547795743325172001485619201) cert47);
      let cert94 := (@Arith.Scl.RealTerm.scale (nat_lit 6553600) cert42);
      let cert95 := (@Arith.Scl.RealTerm.scale (nat_lit 1048577) (1 : ℝ));
      let cert100 := (@Arith.Scl.Pack.full (nat_lit 40134246400) (nat_lit 64646547795743325172001485619201) cert47);
      let cert101 := (@Arith.Scl.Pack.tail (nat_lit 40134246400) (nat_lit 64646547795743325172001485619201) cert47
        (nat_lit 1610757734176181452801) cert40 cert46 cert100);
      let cert106 := (@Arith.Scl.Pack.tail (nat_lit 40134246400) (nat_lit 64646547795743325172001485619201) cert47
        (nat_lit 40134246401) cert42 cert45 cert101);
      let cert107 := (@Arith.Scl.Pack.atomP (nat_lit 40134246400) (nat_lit 64646547795743325172001485619201) cert47
        (nat_lit 1) (1 : ℝ) cert44 cert106);
      let cert125 := (@_root_.HPow.hPow ℝ ℕ ℝ (@_root_.instHPow ℝ ℕ (@_root_.NPow.toPow ℝ (@_root_.Monoid.toNPow ℝ
        (@_root_.Real.instMonoid)))) (@D) (nat_lit 100));
      let cert126 := (@Arith.Scl.Rules.L true cert125);
      let cert127 := (@Arith.Scl.Pack.Slots.nil (nat_lit 30670852));
      let cert128 := (@Arith.Scl.Pack.Slots.cons (nat_lit 30670852) (nat_lit 1) (1 : ℝ) cert127);
      let cert129 := (@Arith.Scl.Pack.Slots.cons (nat_lit 30670852) (nat_lit 30670853) cert126 cert128);
      let cert130 := (@Arith.Scl.Pack.Slots.cons (nat_lit 30670852) (nat_lit 940701223747609) cert42 cert129);
      let cert149 := (@Arith.Scl.Pack.Env.mk (nat_lit 30670852) (nat_lit 28852108950483024740477) cert130);
      let cert150 := (@Arith.Scl.Pack.full (nat_lit 30670852) (nat_lit 28852108950483024740477) cert130);
      let cert153 := (@Arith.Scl.Pack.tail (nat_lit 30670852) (nat_lit 28852108950483024740477) cert130 (nat_lit
        940701223747609) cert42 cert129 cert150);
      let cert154 := (@Arith.Scl.Pack.tail (nat_lit 30670852) (nat_lit 28852108950483024740477) cert130 (nat_lit
        30670853) cert126 cert128 cert153);
      let cert159 := (@_root_.Eq.refl (@_root_.Bool) true);
      let cert160 := (@Arith.Scl.RealTerm.scale (nat_lit 65536) cert126);
      let cert171 := (@Arith.Scl.Rules.L true (@P));
      let cert176 := (@_root_.HMul.hMul ℝ ℝ ℝ (@_root_.instHMul ℝ (@_root_.Real.instMul)) cert125 (@P));
      let cert177 := (@Arith.Scl.Rules.L true cert176);
      let cert178 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4980740));
      let cert179 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 1) (1 : ℝ) cert178);
      let cert180 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 4980741) cert177 cert179);
      let cert181 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 24807780909081) cert126 cert180);
      let cert182 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4980740) (nat_lit 123561131492877009021) cert171 cert181);
      let cert203 := (@Arith.Scl.Pack.Env.mk (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182);
      let cert204 := (@Arith.Scl.Pack.full (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182);
      let cert205 := (@Arith.Scl.Pack.tail (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182 (nat_lit
        123561131492877009021) cert171 cert181 cert204);
      let cert208 := (@Arith.Scl.Pack.tail (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182 (nat_lit
        24807780909081) cert126 cert180 cert205);
      let cert209 := (@Arith.Scl.Pack.tail (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182 (nat_lit
        4980741) cert177 cert179 cert208);
      let cert218 := (@Arith.Scl.Rules.L true (1 : ℝ));
      let cert231 := (@Arith.Scl.RealTerm.scale (nat_lit 65536) cert177);
      let cert240 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4456456));
      let cert241 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) (1 : ℝ) cert240);
      let cert242 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 4456457) cert176 cert241);
      let cert243 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 19860008992849) cert177 cert242);
      let cert259 := (@Arith.Scl.Pack.Env.mk (nat_lit 4456456) (nat_lit 88505276096244875993) cert243);
      let cert260 := (@Arith.Scl.Pack.full (nat_lit 4456456) (nat_lit 88505276096244875993) cert243);
      let cert263 := (@Arith.Scl.Pack.tail (nat_lit 4456456) (nat_lit 88505276096244875993) cert243 (nat_lit
        19860008992849) cert177 cert242 cert260);
      let cert264 := (@Arith.Scl.Pack.tail (nat_lit 4456456) (nat_lit 88505276096244875993) cert243 (nat_lit 4456457)
        cert176 cert241 cert263);
      let cert268 := (@Arith.Scl.Pack.atomP (nat_lit 4456456) (nat_lit 88505276096244875993) cert243 (nat_lit 1) (1 : ℝ)
        cert240 cert264);
      let cert278 := (@Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ));
      let cert291 := (@Arith.Scl.Rules.mul_rules true cert125 (@P));
      let cert295 := ((((cert291).2).2).2).2;
      let cert305 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) (1 : ℝ) (@P) (@Arith.Scl.Rules.one_rule) (@hp));
      let cert330 := ((@Arith.Scl.Rules.npowLit true (@D) (nat_lit 100) cert159)).2;
      let cert335 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4004));
      let cert336 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (1 : ℝ) cert335);
      let cert337 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 4005) (1000 : ℝ) cert336);
      let cert349 := (@Arith.Scl.Pack.Env.mk (nat_lit 4004) (nat_lit 16040025) cert337);
      let cert351 := (@Arith.Scl.Pack.full (nat_lit 4004) (nat_lit 16040025) cert337);
      let cert354 := (@Arith.Scl.Pack.tail (nat_lit 4004) (nat_lit 16040025) cert337 (nat_lit 4005) (1000 : ℝ) cert336
        cert351);
      let cert364 := (@Arith.Scl.Rules.Scale.nat (nat_lit 1000));
      let cert368 := (@Arith.Scl.Pack.concludeLT (nat_lit 4004) (nat_lit 16040025) cert337 (nat_lit 64192184055)
        (@Arith.Scl.RealTerm.zero) (1000 : ℝ) (nat_lit 0) (nat_lit 32076045) (@Arith.Scl.Pack.zeroP cert349)
        (@Arith.Scl.Pack.atomM (nat_lit 4004) (nat_lit 16040025) cert337 (nat_lit 4005) (1000 : ℝ) cert336 cert351)
        (nat_lit 0) cert159 (@Arith.Scl.Pack.sum cert349 (nat_lit 32080051000) (nat_lit 32112133055) true false
        (@Arith.Scl.Pack.mul cert349 (nat_lit 32080051) true (nat_lit 999) (@Arith.Scl.Pack.ofLT cert349
        (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit 32080051) (@Arith.Scl.Pack.zeroM cert349)
        (@Arith.Scl.Pack.atomP (nat_lit 4004) (nat_lit 16040025) cert337 (nat_lit 1) (1 : ℝ) cert335 cert354)
        (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.ofEqRev cert349 (@Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
        (1000 : ℝ) (nat_lit 32080049000) (nat_lit 32084055) (@Arith.Scl.Pack.scaleM cert349 (1 : ℝ) (nat_lit 32080049)
        (nat_lit 1000) (@Arith.Scl.Pack.atomM (nat_lit 4004) (nat_lit 16040025) cert337 (nat_lit 1) (1 : ℝ) cert335
        cert354)) (@Arith.Scl.Pack.atomP (nat_lit 4004) (nat_lit 16040025) cert337 (nat_lit 4005) (1000 : ℝ) cert336
        cert351) (@Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000) (nat_lit 0) cert364))));
      let cert393 := (@Arith.Scl.RealTerm.scale (nat_lit 1275) (1 : ℝ));
      let cert394 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert40);
      let cert405 := (@Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1));
      let cert406 := (@Arith.Scl.Pack.Slots.nil (nat_lit 6124));
      let cert407 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 1) (1 : ℝ) cert406);
      let cert408 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 6125) cert405 cert407);
      let cert409 := (@Arith.Scl.Pack.Slots.cons (nat_lit 6124) (nat_lit 37515625) cert40 cert408);
      let cert424 := (@Arith.Scl.Pack.Env.mk (nat_lit 6124) (nat_lit 229783203125) cert409);
      let cert425 := (@Arith.Scl.Pack.full (nat_lit 6124) (nat_lit 229783203125) cert409);
      let cert426 := (@Arith.Scl.Pack.tail (nat_lit 6124) (nat_lit 229783203125) cert409 (nat_lit 37515625) cert40
        cert408 cert425);
      let cert427 := (@Arith.Scl.Pack.tail (nat_lit 6124) (nat_lit 229783203125) cert409 (nat_lit 6125) cert405 cert407
        cert426);
      let cert432 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert405);
      let cert443 := (@Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1));
      let cert445 := (@Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1));
      let cert446 := (@Arith.Scl.Pack.Slots.nil (nat_lit 7660));
      let cert447 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 1) cert405 cert446);
      let cert448 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 7661) (1 : ℝ) cert447);
      let cert449 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 58690921) cert445 cert448);
      let cert450 := (@Arith.Scl.Pack.Slots.cons (nat_lit 7660) (nat_lit 449631145781) cert443 cert449);
      let cert476 := (@Arith.Scl.Pack.Env.mk (nat_lit 7660) (nat_lit 3444624207828241) cert450);
      let cert477 := (@Arith.Scl.Pack.full (nat_lit 7660) (nat_lit 3444624207828241) cert450);
      let cert478 := (@Arith.Scl.Pack.tail (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit 449631145781)
        cert443 cert449 cert477);
      let cert479 := (@Arith.Scl.Pack.tail (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit 58690921) cert445
        cert448 cert478);
      let cert482 := (@Arith.Scl.Pack.tail (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit 7661) (1 : ℝ)
        cert447 cert479);
      let cert485 := (@Arith.Scl.Pack.atomM (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit 7661) (1 : ℝ)
        cert447 cert479);
      let cert495 := (@Arith.Scl.Rules.L true (2 : ℝ));
      let cert498 := (@Arith.Scl.RealTerm.eqGe cert495 (1 : ℝ) (@Arith.Scl.Rules.Scale.linear cert495 (1 : ℝ) false
        (nat_lit 1) (nat_lit 0) (@Arith.Scl.Rules.Scale.logTwo)));
      let cert505 := (@Arith.Scl.RealTerm.scale (nat_lit 891) (1 : ℝ));
      let cert506 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert443);
      let cert515 := (@Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1));
      let cert516 := (@Arith.Scl.Pack.Slots.nil (nat_lit 5612));
      let cert517 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 1) (1 : ℝ) cert516);
      let cert518 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 5613) cert443 cert517);
      let cert519 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5612) (nat_lit 31505769) cert515 cert518);
      let cert538 := (@Arith.Scl.Pack.Env.mk (nat_lit 5612) (nat_lit 176841881397) cert519);
      let cert539 := (@Arith.Scl.Pack.full (nat_lit 5612) (nat_lit 176841881397) cert519);
      let cert540 := (@Arith.Scl.Pack.tail (nat_lit 5612) (nat_lit 176841881397) cert519 (nat_lit 31505769) cert515
        cert518 cert539);
      let cert541 := (@Arith.Scl.Pack.tail (nat_lit 5612) (nat_lit 176841881397) cert519 (nat_lit 5613) cert443 cert517
        cert540);
      let cert546 := (@Arith.Scl.RealTerm.scale (nat_lit 297) (1 : ℝ));
      let cert547 := (@Arith.Scl.RealTerm.scale (nat_lit 128) cert515);
      let cert556 := (@Arith.Scl.Pack.Slots.nil (nat_lit 5776));
      let cert557 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) (1 : ℝ) cert556);
      let cert558 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 5777) cert515 cert557);
      let cert559 := (@Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 33373729) cert495 cert558);
      let cert578 := (@Arith.Scl.Pack.Env.mk (nat_lit 5776) (nat_lit 192800032433) cert559);
      let cert579 := (@Arith.Scl.Pack.full (nat_lit 5776) (nat_lit 192800032433) cert559);
      let cert580 := (@Arith.Scl.Pack.tail (nat_lit 5776) (nat_lit 192800032433) cert559 (nat_lit 33373729) cert495
        cert558 cert579);
      let cert581 := (@Arith.Scl.Pack.tail (nat_lit 5776) (nat_lit 192800032433) cert559 (nat_lit 5777) cert515 cert557
        cert580);
      let cert616 := (@Arith.Scl.RealTerm.scale (nat_lit 3) cert445);
      (@_root_.Classical.byContradiction cert11 (@fun (xarg1 : (@_root_.Not cert11)) => (@Arith.Scl.Pack.finish (nat_lit
        40134246400) (nat_lit 64646547795743325172001485619201) cert47 (nat_lit
        2594540478143739483608430005007069505126400) (@Arith.Scl.Pack.sum cert89 (nat_lit
        1314623681159113333387472295629172981367168) (nat_lit 1279916796984626150220957709377896523759232) true true
        (@Arith.Scl.Pack.sum cert89 (nat_lit 125812351688243354758650681866627667984768) (nat_lit
        1188811329470869978628821613762545313382400) true false (@Arith.Scl.Pack.mul cert89 (nat_lit
        982908997564401209051958452083028656131) true (nat_lit 127) (@Arith.Scl.Pack.ofLT cert89 cert94 cert95 (nat_lit
        847335231268366911694194848510777753600) (nat_lit 135573766296034297357763603572250902531)
        (@Arith.Scl.Pack.scaleM cert89 cert42 (nat_lit 129293095591486650343962836992001) (nat_lit 6553600)
        (@Arith.Scl.Pack.atomM (nat_lit 40134246400) (nat_lit 64646547795743325172001485619201) cert47 (nat_lit
        40134246401) cert42 cert45 cert101)) (@Arith.Scl.Pack.scaleP cert89 (1 : ℝ) (nat_lit
        129293095591486650344002971238403) (nat_lit 1048577) cert107) (@Arith.Scl.Pack.concludeLT (nat_lit 30670852)
        (nat_lit 28852108950483024740477) cert130 (nat_lit 446241079213448261230208745723) cert94 cert95 (nat_lit
        378170368600750641830710476800) (nat_lit 60507315693941277266589253881) (@Arith.Scl.Pack.scaleP cert149 cert42
        (nat_lit 57704218841667273228563) (nat_lit 6553600) (@Arith.Scl.Pack.atomP (nat_lit 30670852) (nat_lit
        28852108950483024740477) cert130 (nat_lit 940701223747609) cert42 cert129 cert150)) (@Arith.Scl.Pack.scaleM
        cert149 (1 : ℝ) (nat_lit 57704217900966049480953) (nat_lit 1048577) (@Arith.Scl.Pack.atomM (nat_lit 30670852)
        (nat_lit 28852108950483024740477) cert130 (nat_lit 1) (1 : ℝ) cert127 cert154)) (nat_lit 0) cert159
        (@Arith.Scl.Pack.sum cert149 (nat_lit 64289019318298986275330130171) (nat_lit 381952059895149274954878615552)
        true false (@Arith.Scl.Pack.ofLT cert149 cert160 cert95 (nat_lit 3781703624357709008738779136) (nat_lit
        60507315693941277266591351035) (@Arith.Scl.Pack.scaleM cert149 cert126 (nat_lit 57704217900966018810101) (nat_lit
        65536) (@Arith.Scl.Pack.atomM (nat_lit 30670852) (nat_lit 28852108950483024740477) cert130 (nat_lit 30670853)
        cert126 cert128 cert153)) (@Arith.Scl.Pack.scaleP cert149 (1 : ℝ) (nat_lit 57704217900966049480955) (nat_lit
        1048577) (@Arith.Scl.Pack.atomP (nat_lit 30670852) (nat_lit 28852108950483024740477) cert130 (nat_lit 1) (1 : ℝ)
        cert127 cert154)) (@Arith.Scl.Pack.concludeLT (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182
        (nat_lit 1693968663438641893674143583372515) cert160 cert95 (nat_lit 80665115837461447400321070071808) (nat_lit
        1290643084251344411488916176110817) (@Arith.Scl.Pack.scaleP cert203 cert126 (nat_lit
        1230851987265952261357438203) (nat_lit 65536) (@Arith.Scl.Pack.atomP (nat_lit 4980740) (nat_lit
        615425993632963726788264561) cert182 (nat_lit 24807780909081) cert126 cert180 cert205)) (@Arith.Scl.Pack.scaleM
        cert203 (1 : ℝ) (nat_lit 1230851987265927453576529121) (nat_lit 1048577) (@Arith.Scl.Pack.atomM (nat_lit 4980740)
        (nat_lit 615425993632963726788264561) cert182 (nat_lit 1) (1 : ℝ) cert178 cert209)) (nat_lit 0) cert159
        (@Arith.Scl.Pack.sum cert203 (nat_lit 80665123935162135114779075739648) (nat_lit
        1613303539503479758559364507632867) false true (@Arith.Scl.Pack.mul cert203 (nat_lit
        1230852110827058946453538143) false (nat_lit 65535) (@Arith.Scl.Pack.ofLE cert203 (@Arith.Scl.RealTerm.zero)
        cert171 (nat_lit 0) (nat_lit 1230852110827058946453538143) (@Arith.Scl.Pack.zeroM cert203) (@Arith.Scl.Pack.atomP
        (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182 (nat_lit 123561131492877009021) cert171 cert181
        cert204) (@Arith.Scl.chainWW (@Arith.Scl.RealTerm.zero) cert218 cert171 (@Arith.Scl.RealTerm.eqGe cert218
        (@Arith.Scl.RealTerm.zero) (@Arith.Scl.Rules.log_one_rule true)) (@Arith.Scl.liftLe true (1 : ℝ) (@P) (@hp)
        (@Arith.Scl.Rules.one_rule))))) (@Arith.Scl.Pack.sum cert203 (nat_lit 1371308200088804233086181172905187)
        (nat_lit 241995339414675525473183334727680) true false (@Arith.Scl.Pack.ofLT cert203 cert231 cert95 (nat_lit
        80665115837459821597264994697216) (nat_lit 1290643084251344411488916178207971) (@Arith.Scl.Pack.scaleM cert203
        cert177 (nat_lit 1230851987265927453571548381) (nat_lit 65536) (@Arith.Scl.Pack.atomM (nat_lit 4980740) (nat_lit
        615425993632963726788264561) cert182 (nat_lit 4980741) cert177 cert179 cert208)) (@Arith.Scl.Pack.scaleP cert203
        (1 : ℝ) (nat_lit 1230851987265927453576529123) (nat_lit 1048577) (@Arith.Scl.Pack.atomP (nat_lit 4980740)
        (nat_lit 615425993632963726788264561) cert182 (nat_lit 1) (1 : ℝ) cert178 cert209)) (@Arith.Scl.Pack.concludeLT
        (nat_lit 4456456) (nat_lit 88505276096244875993) cert243 (nat_lit 197210110054390170679578903) cert231 cert95
        (nat_lit 11600564850032557741506560) (nat_lit 185609193786344326667175345) (@Arith.Scl.Pack.scaleP cert259
        cert177 (nat_lit 177010572052498744835) (nat_lit 65536) (@Arith.Scl.Pack.atomP (nat_lit 4456456) (nat_lit
        88505276096244875993) cert243 (nat_lit 19860008992849) cert177 cert242 cert260)) (@Arith.Scl.Pack.scaleM cert259
        (1 : ℝ) (nat_lit 177010552192489751985) (nat_lit 1048577) (@Arith.Scl.Pack.atomM (nat_lit 4456456) (nat_lit
        88505276096244875993) cert243 (nat_lit 1) (1 : ℝ) cert240 cert264)) (nat_lit 0) cert159 (@Arith.Scl.Pack.sum
        cert259 (nat_lit 354021104384975047516) (nat_lit 197209756033285785704531387) true true (@Arith.Scl.Pack.ofLT
        cert259 cert176 (1 : ℝ) (nat_lit 177010552192485295529) (nat_lit 177010552192489751987) (@Arith.Scl.Pack.atomM
        (nat_lit 4456456) (nat_lit 88505276096244875993) cert243 (nat_lit 4456457) cert176 cert241 cert263) cert268
        (@Arith.Scl.chainWS cert176 (@S) (1 : ℝ) (@hs) (@Arith.Scl.Asym.realNLe (1 : ℝ) (@S) (@xarg1))))
        (@Arith.Scl.Pack.ofLT cert259 cert231 (@Arith.Scl.RealTerm.add cert176 cert278) (nat_lit
        11600562246941459030802432) (nat_lit 185609193786344326673728955) (@Arith.Scl.Pack.scaleM cert259 cert177
        (nat_lit 177010532332480759137) (nat_lit 65536) (@Arith.Scl.Pack.atomM (nat_lit 4456456) (nat_lit
        88505276096244875993) cert243 (nat_lit 19860008992849) cert177 cert242 cert260)) (@Arith.Scl.Pack.addP cert259
        cert176 cert278 (nat_lit 177010552192494208443) (nat_lit 185609016775792134179520512) (@Arith.Scl.Pack.atomP
        (nat_lit 4456456) (nat_lit 88505276096244875993) cert243 (nat_lit 4456457) cert176 cert241 cert263)
        (@Arith.Scl.Pack.scaleP cert259 (1 : ℝ) (nat_lit 177010552192489751987) (nat_lit 1048576) cert268))
        ((((@Arith.Scl.Rules.log_rules true cert176)).2).1 ((cert295).1 ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit
        100) (@Arith.Scl.Rules.powEven (nat_lit 50)))).1 (@Arith.Scl.RealTerm.weaken (@Arith.Scl.RealTerm.zero) (@P)
        cert305))))))) (@Arith.Scl.Pack.mul cert203 (nat_lit 3692555838236626060076650005) false (nat_lit 65535)
        (@Arith.Scl.Pack.ofEqRev cert203 (@Arith.Scl.RealTerm.add cert126 cert171) cert177 (nat_lit
        2461703850970698606495140142) (nat_lit 1230851987265927453581509863) (@Arith.Scl.Pack.addM cert203 cert126
        cert171 (nat_lit 1230851987265902645795620041) (nat_lit 1230851863704795960699520101) (@Arith.Scl.Pack.atomM
        (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182 (nat_lit 24807780909081) cert126 cert180 cert205)
        (@Arith.Scl.Pack.atomM (nat_lit 4980740) (nat_lit 615425993632963726788264561) cert182 (nat_lit
        123561131492877009021) cert171 cert181 cert204)) (@Arith.Scl.Pack.atomP (nat_lit 4980740) (nat_lit
        615425993632963726788264561) cert182 (nat_lit 4980741) cert177 cert179 cert208)
        ((((((((cert295).2).2).2).2).2).2).1 ((cert291).1 ((cert330).1 (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero)
        (1000 : ℝ) (@D) cert368 (@hd))) cert305)))))))) (@Arith.Scl.Pack.mul cert149 (nat_lit 5828125913927448653486307)
        false (nat_lit 65535) (@Arith.Scl.Pack.ofEqRev cert149 (@Arith.Scl.RealTerm.scale (nat_lit 100) cert42) cert126
        (nat_lit 5770421696026482573334500) (nat_lit 57704217900966080151807) (@Arith.Scl.Pack.scaleM cert149 cert42
        (nat_lit 57704216960264825733345) (nat_lit 100) (@Arith.Scl.Pack.atomM (nat_lit 30670852) (nat_lit
        28852108950483024740477) cert130 (nat_lit 940701223747609) cert42 cert129 cert150)) (@Arith.Scl.Pack.atomP
        (nat_lit 30670852) (nat_lit 28852108950483024740477) cert130 (nat_lit 30670853) cert126 cert128 cert153)
        ((cert330).2).1)))))) (@Arith.Scl.Pack.mul cert89 (nat_lit 181398213115061947422610719873435259) false (nat_lit
        6553599) (@Arith.Scl.Pack.ofLE cert89 cert393 cert394 (nat_lit 164848696879145479188603788328961275) (nat_lit
        16549516235916468234006931544473984) (@Arith.Scl.Pack.scaleM cert89 (1 : ℝ) (nat_lit
        129293095591486650344002971238401) (nat_lit 1275) (@Arith.Scl.Pack.atomM (nat_lit 40134246400) (nat_lit
        64646547795743325172001485619201) cert47 (nat_lit 1) (1 : ℝ) cert44 cert106)) (@Arith.Scl.Pack.scaleP cert89
        cert40 (nat_lit 129293095593097408078179152691203) (nat_lit 128) (@Arith.Scl.Pack.atomP (nat_lit 40134246400)
        (nat_lit 64646547795743325172001485619201) cert47 (nat_lit 1610757734176181452801) cert40 cert46 cert100))
        (@Arith.Scl.Pack.concludeLE (nat_lit 6124) (nat_lit 229783203125) cert409 (nat_lit 762425469967475) cert393
        cert394 (nat_lit 585947167970025) (nat_lit 58819698000000) (@Arith.Scl.Pack.scaleP cert424 (1 : ℝ) (nat_lit
        459566406251) (nat_lit 1275) (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125) cert409 (nat_lit 1) (1
        : ℝ) cert406 cert427)) (@Arith.Scl.Pack.scaleM cert424 cert40 (nat_lit 459528890625) (nat_lit 128)
        (@Arith.Scl.Pack.atomM (nat_lit 6124) (nat_lit 229783203125) cert409 (nat_lit 37515625) cert40 cert408 cert425))
        (nat_lit 0) cert159 false (@Arith.Scl.Pack.sum cert424 (nat_lit 644771668751475) (nat_lit 117653801216000) false
        false (@Arith.Scl.Pack.ofLE cert424 cert393 cert432 (nat_lit 585947167967475) (nat_lit 58824500784000)
        (@Arith.Scl.Pack.scaleM cert424 (1 : ℝ) (nat_lit 459566406249) (nat_lit 1275) (@Arith.Scl.Pack.atomM (nat_lit
        6124) (nat_lit 229783203125) cert409 (nat_lit 1) (1 : ℝ) cert406 cert427)) (@Arith.Scl.Pack.scaleP cert424
        cert405 (nat_lit 459566412375) (nat_lit 128) (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125) cert409
        (nat_lit 6125) cert405 cert407 cert426)) (@Arith.Scl.Pack.concludeLE (nat_lit 7660) (nat_lit 3444624207828241)
        cert450 (nat_lit 16720205904788514167) cert393 cert432 (nat_lit 8783791729971782325) (nat_lit 881823797204029568)
        (@Arith.Scl.Pack.scaleP cert476 (1 : ℝ) (nat_lit 6889248415664143) (nat_lit 1275) (@Arith.Scl.Pack.atomP (nat_lit
        7660) (nat_lit 3444624207828241) cert450 (nat_lit 7661) (1 : ℝ) cert447 cert479)) (@Arith.Scl.Pack.scaleM cert476
        cert405 (nat_lit 6889248415656481) (nat_lit 128) (@Arith.Scl.Pack.atomM (nat_lit 7660) (nat_lit 3444624207828241)
        cert450 (nat_lit 1) cert405 cert446 cert482)) (nat_lit 0) cert159 false (@Arith.Scl.Pack.sum cert476 (nat_lit
        5290942805758550016) (nat_lit 11429263099029964151) false false (@Arith.Scl.Pack.mul cert476 (nat_lit
        13778496889996224) false (nat_lit 383) (@Arith.Scl.Pack.ofLE cert476 (1 : ℝ) cert445 (nat_lit 6889248415648821)
        (nat_lit 6889248474347403) cert485 (@Arith.Scl.Pack.atomP (nat_lit 7660) (nat_lit 3444624207828241) cert450
        (nat_lit 58690921) cert445 cert448 cert478) (@Arith.Scl.chainWW (1 : ℝ) cert495 cert445 cert498
        (@Arith.Scl.RealTerm.eqGe cert445 cert495 (@Arith.Scl.Rules.Scale.K2 true))))) (@Arith.Scl.Pack.sum cert476
        (nat_lit 7020201688333789175) (nat_lit 4409061410696174976) false false (@Arith.Scl.Pack.ofLE cert476 cert505
        cert506 (nat_lit 6138320338343099511) (nat_lit 881881349990689664) (@Arith.Scl.Pack.scaleM cert476 (1 : ℝ)
        (nat_lit 6889248415648821) (nat_lit 891) cert485) (@Arith.Scl.Pack.scaleP cert476 cert443 (nat_lit
        6889698046802263) (nat_lit 128) (@Arith.Scl.Pack.atomP (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit
        449631145781) cert443 cert449 cert477)) (@Arith.Scl.Pack.concludeLE (nat_lit 5612) (nat_lit 176841881397) cert519
        (nat_lit 632032884830451) cert505 cert506 (nat_lit 315132232650345) (nat_lit 45271520919168)
        (@Arith.Scl.Pack.scaleP cert538 (1 : ℝ) (nat_lit 353683762795) (nat_lit 891) (@Arith.Scl.Pack.atomP (nat_lit
        5612) (nat_lit 176841881397) cert519 (nat_lit 1) (1 : ℝ) cert516 cert541)) (@Arith.Scl.Pack.scaleM cert538
        cert443 (nat_lit 353683757181) (nat_lit 128) (@Arith.Scl.Pack.atomM (nat_lit 5612) (nat_lit 176841881397) cert519
        (nat_lit 5613) cert443 cert517 cert540)) (nat_lit 0) cert159 false (@Arith.Scl.Pack.sum cert538 (nat_lit
        450958895776755) (nat_lit 181073989053696) false false (@Arith.Scl.Pack.mul cert538 (nat_lit 150319631925585)
        false (nat_lit 2) (@Arith.Scl.Pack.ofLE cert538 cert546 cert547 (nat_lit 105044077549521) (nat_lit
        45275554376064) (@Arith.Scl.Pack.scaleM cert538 (1 : ℝ) (nat_lit 353683762793) (nat_lit 297)
        (@Arith.Scl.Pack.atomM (nat_lit 5612) (nat_lit 176841881397) cert519 (nat_lit 1) (1 : ℝ) cert516 cert541))
        (@Arith.Scl.Pack.scaleP cert538 cert515 (nat_lit 353715268563) (nat_lit 128) (@Arith.Scl.Pack.atomP (nat_lit
        5612) (nat_lit 176841881397) cert519 (nat_lit 31505769) cert515 cert518 cert539)) (@Arith.Scl.Pack.concludeLE
        (nat_lit 5776) (nat_lit 192800032433) cert559 (nat_lit 785852933675226) cert546 cert547 (nat_lit 114523219265499)
        (nat_lit 49356807563392) (@Arith.Scl.Pack.scaleP cert578 (1 : ℝ) (nat_lit 385600064867) (nat_lit 297)
        (@Arith.Scl.Pack.atomP (nat_lit 5776) (nat_lit 192800032433) cert559 (nat_lit 1) (1 : ℝ) cert556 cert581))
        (@Arith.Scl.Pack.scaleM cert578 cert515 (nat_lit 385600059089) (nat_lit 128) (@Arith.Scl.Pack.atomM (nat_lit
        5776) (nat_lit 192800032433) cert559 (nat_lit 5777) cert515 cert557 cert580)) (nat_lit 1) cert159 false
        (@Arith.Scl.Pack.sum cert578 (nat_lit 458112701055240) (nat_lit 327740232619986) false false (@Arith.Scl.Pack.mul
        cert578 (nat_lit 771233503460) false (nat_lit 593) (@Arith.Scl.Pack.ofLE cert578 (1 : ℝ) cert495 (nat_lit
        385600064865) (nat_lit 385633438595) (@Arith.Scl.Pack.atomM (nat_lit 5776) (nat_lit 192800032433) cert559
        (nat_lit 1) (1 : ℝ) cert556 cert581) (@Arith.Scl.Pack.atomP (nat_lit 5776) (nat_lit 192800032433) cert559
        (nat_lit 33373729) cert495 cert558 cert579) cert498)) (@Arith.Scl.Pack.ofLE cert578 (@Arith.Scl.RealTerm.scale
        (nat_lit 594) cert495) (@Arith.Scl.RealTerm.scale (nat_lit 256) cert515) (nat_lit 229026614535378) (nat_lit
        98713618084608) (@Arith.Scl.Pack.scaleM cert578 cert495 (nat_lit 385566691137) (nat_lit 594)
        (@Arith.Scl.Pack.atomM (nat_lit 5776) (nat_lit 192800032433) cert559 (nat_lit 33373729) cert495 cert558 cert579))
        (@Arith.Scl.Pack.scaleP cert578 cert515 (nat_lit 385600070643) (nat_lit 256) (@Arith.Scl.Pack.atomP (nat_lit
        5776) (nat_lit 192800032433) cert559 (nat_lit 5777) cert515 cert557 cert580)) ((@Arith.Scl.Rules.Scale.enclose
        true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) cert159 cert159)).1))))) (@Arith.Scl.Pack.mul cert538
        (nat_lit 1414640539482) false (nat_lit 127) (@Arith.Scl.Pack.ofEqRev cert538 (@Arith.Scl.RealTerm.scale (nat_lit
        3) cert515) cert443 (nat_lit 1060956771075) (nat_lit 353683768407) (@Arith.Scl.Pack.scaleM cert538 cert515
        (nat_lit 353652257025) (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 5612) (nat_lit 176841881397) cert519 (nat_lit
        31505769) cert515 cert518 cert539)) (@Arith.Scl.Pack.atomP (nat_lit 5612) (nat_lit 176841881397) cert519 (nat_lit
        5613) cert443 cert517 cert540) (@Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5)
        cert159)))))) (@Arith.Scl.Pack.mul cert476 (nat_lit 34445792271063867) false (nat_lit 127)
        (@Arith.Scl.Pack.ofEqRev cert476 (@Arith.Scl.RealTerm.add cert616 cert443) cert405 (nat_lit 27556543855407384)
        (nat_lit 6889248415656483) (@Arith.Scl.Pack.addM cert476 cert616 cert443 (nat_lit 20667745070896683) (nat_lit
        6888798784510701) (@Arith.Scl.Pack.scaleM cert476 cert445 (nat_lit 6889248356965561) (nat_lit 3)
        (@Arith.Scl.Pack.atomM (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit 58690921) cert445 cert448
        cert478)) (@Arith.Scl.Pack.atomM (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit 449631145781) cert443
        cert449 cert477)) (@Arith.Scl.Pack.atomP (nat_lit 7660) (nat_lit 3444624207828241) cert450 (nat_lit 1) cert405
        cert446 cert482) (@Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125)
        cert159 cert159))))))) (@Arith.Scl.Pack.mul cert424 (nat_lit 919170322000) false (nat_lit 127)
        (@Arith.Scl.Pack.ofEqRev cert424 cert405 cert40 (nat_lit 459566400125) (nat_lit 459603921875)
        (@Arith.Scl.Pack.atomM (nat_lit 6124) (nat_lit 229783203125) cert409 (nat_lit 6125) cert405 cert407 cert426)
        (@Arith.Scl.Pack.atomP (nat_lit 6124) (nat_lit 229783203125) cert409 (nat_lit 37515625) cert40 cert408 cert425)
        (@Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1) cert364))))))))
        (@Arith.Scl.Pack.sum cert89 (nat_lit 1062998977781275422348640045935449207996032) (nat_lit
        216917819203350727872317663442447315763200) true false (@Arith.Scl.Pack.mul cert89 (nat_lit
        129293095591486650344002971238403) true (nat_lit 8221622143) (@Arith.Scl.Pack.ofLT cert89
        (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit 129293095591486650344002971238403) (@Arith.Scl.Pack.zeroM
        cert89) cert107 (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.mul cert89 (nat_lit
        258586191181362542953869895270404) false (nat_lit 838860799) (@Arith.Scl.Pack.ofLE cert89 cert40 cert42 (nat_lit
        129293095589875892609826789785601) (nat_lit 129293095591486650344043105484803) (@Arith.Scl.Pack.atomM (nat_lit
        40134246400) (nat_lit 64646547795743325172001485619201) cert47 (nat_lit 1610757734176181452801) cert40 cert46
        cert100) (@Arith.Scl.Pack.atomP (nat_lit 40134246400) (nat_lit 64646547795743325172001485619201) cert47 (nat_lit
        40134246401) cert42 cert45 cert101) (@Arith.Scl.liftLe true (1000 : ℝ) (@D) (@hd) cert368))))) cert159))))) hz
  have hpos : 0 < (q i).totalDegree := by
    exact (
        let cert23 := (@_root_.MvPolynomial.totalDegree (@_root_.Int) (@ι) (@_root_.Int.instCommSemiring) (@q (@i)));
        let cert24 := (@_root_.LT.lt ℕ (@_root_.instLTNat) (nat_lit 0) cert23);
        let cert43 := (@_root_.instHMul ℝ (@_root_.Real.instMul));
        let cert49 := (@_root_.instHDiv ℝ (@_root_.DivInvMonoid.toDiv ℝ (@_root_.Real.instDivInvMonoid)));
        let cert59 := (@_root_.instHPow ℝ ℕ (@_root_.NPow.toPow ℝ (@_root_.Monoid.toNPow ℝ (@_root_.Real.instMonoid))));
        let cert64 := (@_root_.HPow.hPow ℝ ℕ ℝ cert59 (@D) (nat_lit 6));
        let cert65 := (@_root_.HMul.hMul ℝ ℝ ℝ cert43 (@P) cert64);
        let cert66 := (@_root_.HDiv.hDiv ℝ ℝ ℝ cert49 (@S) cert65);
        let cert70 := (@_root_.HMul.hMul ℝ ℝ ℝ cert43 cert66 (@u (@i)));
        let cert73 := (@_root_.HAdd.hAdd ℝ ℝ ℝ (@_root_.instHAdd ℝ (@_root_.Real.instAdd)) cert70 (@v (@i)));
        let cert75 := (@Arith.Scl.Pack.Slots.nil (nat_lit 12));
        let cert76 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cert70 cert75);
        let cert77 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 13) (@v (@i)) cert76);
        let cert78 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 169) cert73 cert77);
        let cert98 := (@Arith.Scl.Pack.Env.mk (nat_lit 12) (nat_lit 2197) cert78);
        let cert104 := (@Arith.Scl.Pack.zeroM cert98);
        let cert108 := (@Arith.Scl.Pack.full (nat_lit 12) (nat_lit 2197) cert78);
        let cert109 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert78 (nat_lit 169) cert73 cert77 cert108);
        let cert110 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert78 (nat_lit 13) (@v (@i)) cert76 cert109);
        let cert132 := (@_root_.HPow.hPow ℝ ℕ ℝ cert59 (@D) (nat_lit 100));
        let cert158 := (@Arith.Scl.RealTerm.weaken (@Arith.Scl.RealTerm.zero) (@P) (@Arith.Scl.chainSW
          (@Arith.Scl.RealTerm.zero) (1 : ℝ) (@P) (@Arith.Scl.Rules.one_rule) (@hp)));
        let cert203 := (@_root_.HMul.hMul ℝ ℝ ℝ cert43 (5 : ℝ) (@S));
        let cert205 := (@_root_.Nat.cast ℝ (@_root_.Real.instNatCast) cert23);
        let cert206 := (@_root_.HMul.hMul ℝ ℝ ℝ cert43 cert203 cert205);
        let cert207 := (@_root_.Neg.neg ℝ (@_root_.Real.instNeg) cert206);
        let cert212 := (@Arith.Scl.Pack.Slots.nil (nat_lit 8));
        let cert213 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) cert206 cert212);
        let cert214 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 9) cert207 cert213);
        let cert223 := (@Arith.Scl.Pack.Env.mk (nat_lit 8) (nat_lit 81) cert214);
        let cert224 := (@Arith.Scl.Pack.zeroP cert223);
        let cert226 := (@Arith.Scl.Pack.full (nat_lit 8) (nat_lit 81) cert214);
        let cert230 := (@_root_.Eq.refl (@_root_.Bool) true);
        let cert231 := (@Arith.Scl.Pack.tail (nat_lit 8) (nat_lit 81) cert214 (nat_lit 9) cert207 cert213 cert226);
        let cert247 := ((@Arith.Scl.Rules.nat_rules cert23)).1;
        let cert248 := (@_root_.Nat.cast ℝ (@_root_.Real.instNatCast) (nat_lit 0));
        let cert281 := (@_root_.HMul.hMul ℝ ℝ ℝ cert43 cert205 (@S));
        let cert282 := (@_root_.HPow.hPow ℝ ℕ ℝ cert59 (@D) (nat_lit 3));
        let cert283 := (@_root_.HDiv.hDiv ℝ ℝ ℝ cert49 cert281 cert282);
        let cert284 := (@_root_.Neg.neg ℝ (@_root_.Real.instNeg) cert283);
        let cert302 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert282);
        let cert303 := (@_root_.HMul.hMul ℝ ℝ ℝ cert43 cert281 cert302);
        let cert304 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) cert303 cert212);
        let cert305 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 9) cert284 cert304);
        let cert309 := (@Arith.Scl.Pack.full (nat_lit 8) (nat_lit 81) cert305);
        let cert311 := (@Arith.Scl.Pack.Env.mk (nat_lit 8) (nat_lit 81) cert305);
        let cert312 := (@Arith.Scl.Pack.zeroM cert311);
        let cert313 := (@Arith.Scl.Pack.tail (nat_lit 8) (nat_lit 81) cert305 (nat_lit 9) cert284 cert304 cert309);
        (@_root_.Classical.byContradiction cert24 (@fun (xarg1 : (@_root_.Not cert24)) => let cert257 :=
          (@Arith.Scl.chainWW cert205 cert248 (@Arith.Scl.RealTerm.zero) (@Arith.Scl.Asym.natNLt (nat_lit 0) cert23
          (@xarg1)) (@Arith.Scl.RealTerm.eqLe cert248 (@Arith.Scl.RealTerm.zero) (@Arith.Scl.Rules.Scale.zeroLinear cert248
          (1 : ℝ) false (nat_lit 1) (@Arith.Scl.Rules.Scale.nat (nat_lit 0)))));
        let cert336 := (((((((((((@Arith.Scl.Rules.mul_rules true cert205 (@S))).2).2).2).2).2).2).2).2).1 cert247 cert257);
        (@Arith.Scl.Pack.finish (nat_lit 12) (nat_lit 2197) cert78 (nat_lit 26364) (@Arith.Scl.Pack.sum cert98 (nat_lit
          8802) (nat_lit 17562) false true (@Arith.Scl.Pack.sum cert98 (nat_lit 4395) (nat_lit 4407) false false
          (@Arith.Scl.Pack.ofLE cert98 (@Arith.Scl.RealTerm.zero) cert70 (nat_lit 0) (nat_lit 4395) cert104
          (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert78 (nat_lit 1) cert70 cert75 cert110)
          (((((((@Arith.Scl.Rules.mul_rules true cert66 (@u (@i)))).2).2).2).2).1 (((((((@Arith.Scl.Rules.mul_rules true
          (@S) (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert65))).2).2).2).2).1 (@Arith.Scl.chainWW
          (@Arith.Scl.RealTerm.zero) (@_root_.HMul.hMul ℝ ℝ ℝ cert43 cert132 (@P)) (@S) (((((((@Arith.Scl.Rules.mul_rules
          true cert132 (@P))).2).2).2).2).1 ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit 100) (@Arith.Scl.Rules.powEven
          (nat_lit 50)))).1 cert158) (@hs)) ((((((@Arith.Scl.Rules.inv_rules true cert65)).2).2).2).1
          (((((((@Arith.Scl.Rules.mul_rules true (@P) cert64)).2).2).2).2).1 cert158 ((@Arith.Scl.Rules.powEvenRules (@D)
          (nat_lit 6) (@Arith.Scl.Rules.powEven (nat_lit 3)))).1))) (@hus))) (@Arith.Scl.Pack.ofLE cert98
          (@Arith.Scl.RealTerm.zero) (@v (@i)) (nat_lit 0) (nat_lit 4407) cert104 (@Arith.Scl.Pack.atomP (nat_lit 12)
          (nat_lit 2197) cert78 (nat_lit 13) (@v (@i)) cert76 cert109) (@Arith.Scl.chainWW (@Arith.Scl.RealTerm.zero)
          cert207 (@v (@i)) (@Arith.Scl.Pack.concludeLE (nat_lit 8) (nat_lit 81) cert214 (nat_lit 495)
          (@Arith.Scl.RealTerm.zero) cert207 (nat_lit 0) (nat_lit 153) cert224 (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit
          81) cert214 (nat_lit 9) cert207 cert213 cert226) (nat_lit 0) cert230 false (@Arith.Scl.Pack.sum cert223 (nat_lit
          161) (nat_lit 334) false false (@Arith.Scl.Pack.ofLE cert223 cert206 (@Arith.Scl.RealTerm.zero) (nat_lit 161)
          (nat_lit 0) (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit 81) cert214 (nat_lit 1) cert206 cert212 cert231) cert224
          (@Arith.Scl.RealTerm.eqLe cert206 (@Arith.Scl.RealTerm.zero) ((((((((((((@Arith.Scl.Rules.mul_rules true cert203
          cert205)).2).2).2).2).2).2).2).2).2).1 cert247 cert257))) (@Arith.Scl.Pack.ofEqRev cert223
          (@Arith.Scl.RealTerm.neg cert206) cert207 (nat_lit 163) (nat_lit 171) (@Arith.Scl.Pack.negM cert223 cert206
          (nat_lit 163) (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit 81) cert214 (nat_lit 1) cert206 cert212 cert231))
          (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit 81) cert214 (nat_lit 9) cert207 cert213 cert226)
          (@Arith.Scl.Rules.neg_rule cert206)))) (@hvl)))) (@Arith.Scl.Pack.sum cert98 (nat_lit 4225) (nat_lit 13337) true
          false (@Arith.Scl.Pack.ofLT cert98 cert73 (@Arith.Scl.RealTerm.zero) (nat_lit 4225) (nat_lit 0)
          (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert78 (nat_lit 169) cert73 cert77 cert108)
          (@Arith.Scl.Pack.zeroP cert98) (@Arith.Scl.chainSW cert73 cert284 (@Arith.Scl.RealTerm.zero) (@hi)
          (@Arith.Scl.Pack.concludeLE (nat_lit 8) (nat_lit 81) cert305 (nat_lit 477) cert284 (@Arith.Scl.RealTerm.zero)
          (nat_lit 171) (nat_lit 0) (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit 81) cert305 (nat_lit 9) cert284 cert304
          cert309) cert312 (nat_lit 0) cert230 false (@Arith.Scl.Pack.sum cert311 (nat_lit 163) (nat_lit 314) false false
          (@Arith.Scl.Pack.ofLE cert311 (@Arith.Scl.RealTerm.zero) cert303 (nat_lit 0) (nat_lit 163) cert312
          (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit 81) cert305 (nat_lit 1) cert303 cert212 cert313)
          (@Arith.Scl.RealTerm.eqGe cert303 (@Arith.Scl.RealTerm.zero) (((((((((((@Arith.Scl.Rules.mul_rules true cert281
          cert302)).2).2).2).2).2).2).2).2).1 (@Arith.Scl.RealTerm.eqGe cert281 (@Arith.Scl.RealTerm.zero) cert336)
          (@Arith.Scl.RealTerm.eqLe cert281 (@Arith.Scl.RealTerm.zero) cert336)))) (@Arith.Scl.Pack.ofEq cert311 cert284
          (@Arith.Scl.RealTerm.neg cert303) (nat_lit 153) (nat_lit 161) (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit 81)
          cert305 (nat_lit 9) cert284 cert304 cert309) (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit 81) cert305 (nat_lit 1)
          cert303 cert212 cert313) (@Arith.Scl.Rules.neg_rule cert283)))))) (@Arith.Scl.Pack.ofEqRev cert98
          (@Arith.Scl.RealTerm.add cert70 (@v (@i))) cert73 (nat_lit 8774) (nat_lit 4563) (@Arith.Scl.Pack.addM cert98
          cert70 (@v (@i)) (nat_lit 4393) (nat_lit 4381) (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert78 (nat_lit
          1) cert70 cert75 cert110) (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert78 (nat_lit 13) (@v (@i)) cert76
          cert109)) (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert78 (nat_lit 169) cert73 cert77 cert108)
          (@Arith.Scl.Rules.add_rule cert70 (@v (@i)))))) cert230))))
  refine ⟨q i, qpr i hpos, hpos, (hu i).bound.mono ?_, (hv i).bound.mono ?_⟩
  · exact (
      let cert15 := (@_root_.instHMul ℝ (@_root_.Real.instMul));
      let cert23 := (@_root_.instHPow ℝ ℕ (@_root_.NPow.toPow ℝ (@_root_.Monoid.toNPow ℝ (@_root_.Real.instMonoid))));
      let cert30 := (@_root_.HPow.hPow ℝ ℕ ℝ cert23 (@D) (nat_lit 10));
      let cert43 := (@_root_.MvPolynomial.totalDegree (@_root_.Int) (@ι) (@_root_.Int.instCommSemiring) (@q (@i)));
      let cert44 := (@_root_.Nat.cast ℝ (@_root_.Real.instNatCast) cert43);
      let cert45 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert30 cert44);
      let cert47 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert45 (@P));
      let cert48 := (@_root_.LE.le ℝ (@_root_.Real.instLE) (@u (@i)) cert47);
      let cert80 := (@Arith.Scl.Rules.L true (@D));
      let cert83 := (@Arith.Scl.Rules.Scale.K true (nat_lit 125) (nat_lit 1));
      let cert84 := (@Arith.Scl.Rules.L true cert45);
      let cert86 := (@Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1));
      let cert87 := (@Arith.Scl.Rules.L true cert47);
      let cert89 := (@Arith.Scl.Rules.Scale.K true (nat_lit 1000) (nat_lit 1));
      let cert92 := (@Arith.Scl.Rules.L true (@v (@i)));
      let cert106 := (@Arith.Scl.Rules.L true (1000 : ℝ));
      let cert110 := (@_root_.HPow.hPow ℝ ℕ ℝ cert23 (@D) (nat_lit 6));
      let cert111 := (@Arith.Scl.Rules.L true cert110);
      let cert112 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 (@P) cert110);
      let cert113 := (@Arith.Scl.Rules.L true cert112);
      let cert114 := (@Arith.Scl.Rules.L true (@P));
      let cert117 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert112);
      let cert118 := (@Arith.Scl.Rules.L true cert117);
      let cert120 := (@Arith.Scl.Rules.Scale.K true (nat_lit 5) (nat_lit 1));
      let cert122 := (@Arith.Scl.Rules.L true (@S));
      let cert123 := (@Arith.Scl.Rules.L true cert30);
      let cert124 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert44 (@S));
      let cert125 := (@Arith.Scl.Rules.L true cert124);
      let cert126 := (@Arith.Scl.Rules.L true (@u (@i)));
      let cert128 := (@Arith.Scl.Rules.L true (@_root_.HMul.hMul ℝ ℝ ℝ cert15 (@S) cert117));
      let cert134 := (@_root_.instHDiv ℝ (@_root_.DivInvMonoid.toDiv ℝ (@_root_.Real.instDivInvMonoid)));
      let cert135 := (@_root_.HDiv.hDiv ℝ ℝ ℝ cert134 (@S) cert112);
      let cert136 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert135 (@u (@i)));
      let cert137 := (@Arith.Scl.Rules.L true cert136);
      let cert147 := (@Arith.Scl.Rules.L true (2 : ℝ));
      let cert148 := (@Arith.Scl.Rules.L true cert44);
      let cert154 := (@Arith.Scl.Pack.Slots.nil (nat_lit 34992));
      let cert155 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 1) (1 : ℝ) cert154);
      let cert156 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 34993) cert148 cert155);
      let cert157 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 1224510049) cert147 cert156);
      let cert158 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 42849280144657) cert137 cert157);
      let cert159 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 1499424860101982401) cert128 cert158);
      let cert160 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 52469374129548670158193) cert126 cert159);
      let cert161 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 1836060808915296614845647649) cert125 cert160);
      let cert162 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 64249275886372974443293748181457) cert123
        cert161);
      let cert163 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 2248274911091849494694178130113724801) cert122
        cert162);
      let cert164 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 78673883963837089367833375307069571961393)
        cert120 cert163);
      let cert165 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit 2753035221546551268248593302120285531645025249)
        cert118 cert164);
      let cert166 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        96336961507578468529823025421095151608854368538257) cert114 cert165);
      let cert167 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        3371119294034693349264097128560382640248640918259227201) cert113 cert166);
      let cert168 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        117965577456156024370798550819713469730220691652645137444593) cert111 cert167);
      let cert169 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        4127969451923267760807353688834233446269612663001011294598642849) cert106 cert168);
      let cert170 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        144450035031150908753931727633376330985312555916394388231890309215057) cert92 cert169);
      let cert171 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        5054740075845063750026332945074737950169042269182388827398537590362489601) cert89 cert170);
      let cert172 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        176880519474046315804671468747000305090265296125499332237157025899554598607793) cert87 cert171);
      let cert173 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        6189580017955302728952868705863781676023653507319598132974835807303114069082500449) cert86 cert172);
      let cert174 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        216591973568309908394247734624291312189095707181634697467188429404957870619403938211857) cert84 cert173);
      let cert175 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        7579202931075868624439910977707825887433026081406942968469324710167690766584802009847512001) cert83 cert174);
      let cert176 := (@Arith.Scl.Pack.Slots.cons (nat_lit 34992) (nat_lit
        265219048167137870775025804842929951278943881666673155295647079582898002995101976730593987450993) cert80 cert175);
      let cert314 := (@Arith.Scl.Pack.Env.mk (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176);
      let cert319 := (@Arith.Scl.RealTerm.scale (nat_lit 594) cert147);
      let cert320 := (@Arith.Scl.RealTerm.scale (nat_lit 256) cert120);
      let cert325 := (@Arith.Scl.Pack.full (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176);
      let cert326 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 265219048167137870775025804842929951278943881666673155295647079582898002995101976730593987450993) cert80
        cert175 cert325);
      let cert327 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 7579202931075868624439910977707825887433026081406942968469324710167690766584802009847512001) cert83
        cert174 cert326);
      let cert328 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 216591973568309908394247734624291312189095707181634697467188429404957870619403938211857) cert84 cert173
        cert327);
      let cert329 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 6189580017955302728952868705863781676023653507319598132974835807303114069082500449) cert86 cert172
        cert328);
      let cert330 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 176880519474046315804671468747000305090265296125499332237157025899554598607793) cert87 cert171 cert329);
      let cert331 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 5054740075845063750026332945074737950169042269182388827398537590362489601) cert89 cert170 cert330);
      let cert332 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 144450035031150908753931727633376330985312555916394388231890309215057) cert92 cert169 cert331);
      let cert333 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 4127969451923267760807353688834233446269612663001011294598642849) cert106 cert168 cert332);
      let cert334 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 117965577456156024370798550819713469730220691652645137444593) cert111 cert167 cert333);
      let cert335 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 3371119294034693349264097128560382640248640918259227201) cert113 cert166 cert334);
      let cert336 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 96336961507578468529823025421095151608854368538257) cert114 cert165 cert335);
      let cert337 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 2753035221546551268248593302120285531645025249) cert118 cert164 cert336);
      let cert338 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 78673883963837089367833375307069571961393) cert120 cert163 cert337);
      let cert339 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 2248274911091849494694178130113724801) cert122 cert162 cert338);
      let cert340 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 64249275886372974443293748181457) cert123 cert161 cert339);
      let cert341 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1836060808915296614845647649) cert125 cert160 cert340);
      let cert342 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 52469374129548670158193) cert126 cert159 cert341);
      let cert343 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1499424860101982401) cert128 cert158 cert342);
      let cert344 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 42849280144657) cert137 cert157 cert343);
      let cert345 := (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1224510049) cert147 cert156 cert344);
      let cert355 := (@_root_.Eq.refl (@_root_.Bool) true);
      let cert357 := ((@Arith.Scl.Rules.Scale.enclose true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) cert355
        cert355)).1;
      let cert364 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1224510049) cert147 cert156 cert344);
      let cert365 := (@Arith.Scl.Pack.tail (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 34993) cert148 cert155 cert364);
      let cert373 := (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1224510049) cert147 cert156 cert344);
      let cert376 := (@Arith.Scl.Rules.Scale.linear cert147 (1 : ℝ) false (nat_lit 1) (nat_lit 0)
        (@Arith.Scl.Rules.Scale.logTwo));
      let cert379 := (@Arith.Scl.RealTerm.scale (nat_lit 10) cert80);
      let cert385 := ((@Arith.Scl.Rules.npowLit true (@D) (nat_lit 10) cert355)).2;
      let cert391 := (@Arith.Scl.RealTerm.neg cert113);
      let cert397 := (@Arith.Scl.Rules.inv_rules true cert112);
      let cert405 := (@Arith.Scl.RealTerm.scale (nat_lit 6) cert80);
      let cert407 := (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 265219048167137870775025804842929951278943881666673155295647079582898002995101976730593987450993) cert80
        cert175 cert325);
      let cert410 := ((@Arith.Scl.Rules.npowLit true (@D) (nat_lit 6) cert355)).2;
      let cert419 := (@Arith.Scl.Rules.Scale.nat (nat_lit 1000));
      let cert420 := (@Arith.Scl.Rules.Scale.liftUnit true (1000 : ℝ) false (nat_lit 1000) (nat_lit 1) cert419);
      let cert425 := (@Arith.Scl.RealTerm.scale (nat_lit 3) cert86);
      let cert426 := (@Arith.Scl.RealTerm.add cert425 cert83);
      let cert434 := (@Arith.Scl.Rules.Scale.Kproduct true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) cert355
        cert355);
      let cert439 := (@Arith.Scl.Rules.Scale.K2 true);
      let cert442 := (@Arith.Scl.RealTerm.scale (nat_lit 3) cert120);
      let cert447 := (@Arith.Scl.Rules.Scale.Kpower true (nat_lit 125) (nat_lit 3) (nat_lit 5) cert355);
      let cert462 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4004));
      let cert463 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (1 : ℝ) cert462);
      let cert464 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 4005) (1000 : ℝ) cert463);
      let cert476 := (@Arith.Scl.Pack.Env.mk (nat_lit 4004) (nat_lit 16040025) cert464);
      let cert478 := (@Arith.Scl.Pack.full (nat_lit 4004) (nat_lit 16040025) cert464);
      let cert481 := (@Arith.Scl.Pack.tail (nat_lit 4004) (nat_lit 16040025) cert464 (nat_lit 4005) (1000 : ℝ) cert463
        cert478);
      let cert492 := (@Arith.Scl.Pack.concludeLT (nat_lit 4004) (nat_lit 16040025) cert464 (nat_lit 64192184055)
        (@Arith.Scl.RealTerm.zero) (1000 : ℝ) (nat_lit 0) (nat_lit 32076045) (@Arith.Scl.Pack.zeroP cert476)
        (@Arith.Scl.Pack.atomM (nat_lit 4004) (nat_lit 16040025) cert464 (nat_lit 4005) (1000 : ℝ) cert463 cert478)
        (nat_lit 0) cert355 (@Arith.Scl.Pack.sum cert476 (nat_lit 32080051000) (nat_lit 32112133055) true false
        (@Arith.Scl.Pack.mul cert476 (nat_lit 32080051) true (nat_lit 999) (@Arith.Scl.Pack.ofLT cert476
        (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit 32080051) (@Arith.Scl.Pack.zeroM cert476)
        (@Arith.Scl.Pack.atomP (nat_lit 4004) (nat_lit 16040025) cert464 (nat_lit 1) (1 : ℝ) cert462 cert481)
        (@Arith.Scl.Rules.one_rule))) (@Arith.Scl.Pack.ofEqRev cert476 (@Arith.Scl.RealTerm.scale (nat_lit 1000) (1 : ℝ))
        (1000 : ℝ) (nat_lit 32080049000) (nat_lit 32084055) (@Arith.Scl.Pack.scaleM cert476 (1 : ℝ) (nat_lit 32080049)
        (nat_lit 1000) (@Arith.Scl.Pack.atomM (nat_lit 4004) (nat_lit 16040025) cert464 (nat_lit 1) (1 : ℝ) cert462
        cert481)) (@Arith.Scl.Pack.atomP (nat_lit 4004) (nat_lit 16040025) cert464 (nat_lit 4005) (1000 : ℝ) cert463
        cert478) (@Arith.Scl.Rules.Scale.linear (1000 : ℝ) (1 : ℝ) false (nat_lit 1000) (nat_lit 0) cert419))));
      let cert493 := (@Arith.Scl.liftLe true (1000 : ℝ) (@D) (@hd) cert492);
      let cert496 := (@Arith.Scl.RealTerm.add cert123 cert148);
      let cert502 := (@Arith.Scl.Rules.mul_rules true cert30 cert44);
      let cert506 := ((((cert502).2).2).2).2;
      let cert517 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) (1000 : ℝ) (@D) cert492 (@hd));
      let cert520 := (@_root_.Nat.cast ℝ (@_root_.Real.instNatCast) (nat_lit 0));
      let cert543 := (@Arith.Scl.chainWS (@Arith.Scl.RealTerm.zero) cert520 cert44 (@Arith.Scl.RealTerm.eqGe cert520
        (@Arith.Scl.RealTerm.zero) (@Arith.Scl.Rules.Scale.zeroLinear cert520 (1 : ℝ) false (nat_lit 1)
        (@Arith.Scl.Rules.Scale.nat (nat_lit 0)))) ((@Arith.Scl.Asym.natLt (nat_lit 0) cert43 (@hpos))).1);
      let cert544 := ((cert502).1 ((cert385).1 cert517) cert543);
      let cert545 := ((((((((cert506).2).2).2).2).2).2).1 cert544);
      let cert549 := (@Arith.Scl.RealTerm.add cert114 cert111);
      let cert555 := (@Arith.Scl.Rules.mul_rules true (@P) cert110);
      let cert559 := ((((cert555).2).2).2).2;
      let cert570 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) (1 : ℝ) (@P) (@Arith.Scl.Rules.one_rule) (@hp));
      let cert573 := ((cert555).1 cert570 ((cert410).1 cert517));
      let cert574 := ((((((((cert559).2).2).2).2).2).2).1 cert573);
      let cert583 := (@Arith.Scl.Rules.mul_rules true cert45 (@P));
      let cert585 := ((cert583).1 cert544 cert570);
      let cert589 := (@Arith.Scl.RealTerm.add cert84 cert114);
      let cert597 := ((((cert583).2).2).2).2;
      let cert605 := ((((((((cert597).2).2).2).2).2).2).1 cert585);
      let cert611 := (@Arith.Scl.RealTerm.add cert122 cert118);
      let cert616 := (@Arith.Scl.Rules.mul_rules true (@S) cert117);
      let cert620 := ((((cert616).2).2).2).2;
      let cert632 := (@_root_.HPow.hPow ℝ ℕ ℝ cert23 (@D) (nat_lit 100));
      let cert633 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert632 (@P));
      let cert634 := (@Arith.Scl.Rules.mul_rules true cert632 (@P));
      let cert637 := ((@Arith.Scl.Rules.npowLit true (@D) (nat_lit 100) cert355)).2;
      let cert640 := ((cert634).1 ((cert637).1 cert517) cert570);
      let cert643 := (@Arith.Scl.chainSW (@Arith.Scl.RealTerm.zero) cert633 (@S) cert640 (@hs));
      let cert647 := ((cert616).1 cert643 (((cert397).2).1 cert573));
      let cert648 := ((((((((cert620).2).2).2).2).2).2).1 cert647);
      let cert651 := (@Arith.Scl.RealTerm.add cert148 cert122);
      let cert656 := (@Arith.Scl.Rules.mul_rules true cert44 (@S));
      let cert660 := ((((cert656).2).2).2).2;
      let cert669 := ((cert656).1 cert543 cert643);
      let cert670 := ((((((((cert660).2).2).2).2).2).2).1 cert669);
      let cert674 := (@Arith.Scl.RealTerm.add cert128 cert126);
      let cert679 := (@Arith.Scl.Rules.mul_rules true cert135 (@u (@i)));
      let cert683 := ((((cert679).2).2).2).2;
      let cert700 := (@Arith.Scl.Rules.nat_rules cert43);
      let cert704 := (@Arith.Scl.RealTerm.weaken (@Arith.Scl.RealTerm.zero) (@P) cert570);
      let cert723 := (@_root_.HAdd.hAdd ℝ ℝ ℝ (@_root_.instHAdd ℝ (@_root_.Real.instAdd)) cert136 (@v (@i)));
      let cert724 := (@Arith.Scl.Pack.Slots.nil (nat_lit 12));
      let cert725 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cert136 cert724);
      let cert726 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 13) (@v (@i)) cert725);
      let cert727 := (@Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 169) cert723 cert726);
      let cert736 := (@Arith.Scl.RealTerm.neg (@v (@i)));
      let cert739 := (@Arith.Scl.Pack.full (nat_lit 12) (nat_lit 2197) cert727);
      let cert740 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert727 (nat_lit 169) cert723 cert726 cert739);
      let cert741 := (@Arith.Scl.Pack.tail (nat_lit 12) (nat_lit 2197) cert727 (nat_lit 13) (@v (@i)) cert725 cert740);
      let cert742 := (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert727 (nat_lit 1) cert136 cert724 cert741);
      let cert743 := (@Arith.Scl.Pack.Env.mk (nat_lit 12) (nat_lit 2197) cert727);
      let cert744 := (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert727 (nat_lit 13) (@v (@i)) cert725 cert740);
      let cert746 := (@Arith.Scl.RealTerm.add cert136 (@v (@i)));
      let cert752 := (@Arith.Scl.Rules.add_rule cert136 (@v (@i)));
      let cert753 := (@Arith.Scl.Pack.ofEqRev cert743 cert746 cert723 (nat_lit 8774) (nat_lit 4563) (@Arith.Scl.Pack.addM
        cert743 cert136 (@v (@i)) (nat_lit 4393) (nat_lit 4381) (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197)
        cert727 (nat_lit 1) cert136 cert724 cert741) (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert727 (nat_lit
        13) (@v (@i)) cert725 cert740)) (@Arith.Scl.Pack.atomP (nat_lit 12) (nat_lit 2197) cert727 (nat_lit 169) cert723
        cert726 cert739) cert752);
      let cert760 := (@_root_.HPow.hPow ℝ ℕ ℝ cert23 (@D) (nat_lit 3));
      let cert761 := (@_root_.HDiv.hDiv ℝ ℝ ℝ cert134 cert124 cert760);
      let cert762 := (@_root_.Neg.neg ℝ (@_root_.Real.instNeg) cert761);
      let cert784 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert760);
      let cert785 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert124 cert784);
      let cert786 := (@Arith.Scl.Pack.Slots.nil (nat_lit 8));
      let cert787 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) cert785 cert786);
      let cert788 := (@Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 9) cert762 cert787);
      let cert796 := (@Arith.Scl.Pack.full (nat_lit 8) (nat_lit 81) cert788);
      let cert798 := (@Arith.Scl.Pack.Env.mk (nat_lit 8) (nat_lit 81) cert788);
      let cert799 := (@Arith.Scl.Pack.zeroM cert798);
      let cert800 := (@Arith.Scl.Pack.tail (nat_lit 8) (nat_lit 81) cert788 (nat_lit 9) cert762 cert787 cert796);
      let cert802 := (@Arith.Scl.Rules.mul_rules true cert124 cert784);
      let cert806 := ((((cert802).2).2).2).2;
      let cert813 := ((((cert634).2).2).2).2;
      let cert820 := (@Arith.Scl.chainWW (@Arith.Scl.RealTerm.zero) cert633 (@S) ((cert813).1
        ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit 100) (@Arith.Scl.Rules.powEven (nat_lit 50)))).1 cert704) (@hs));
      let cert822 := (@Arith.Scl.Rules.inv_rules true cert760);
      let cert826 := ((@Arith.Scl.Rules.npowLit true (@D) (nat_lit 3) cert355)).2;
      let cert829 := (((cert822).2).1 ((cert826).1 cert517));
      let cert831 := ((cert806).1 ((cert660).1 (cert700).1 cert820) (@Arith.Scl.RealTerm.weaken
        (@Arith.Scl.RealTerm.zero) cert784 cert829));
      let cert833 := (@Arith.Scl.RealTerm.neg cert785);
      let cert837 := (@Arith.Scl.Rules.neg_rule cert761);
      let cert843 := (@Arith.Scl.Pack.ofLE cert743 cert723 (@Arith.Scl.RealTerm.zero) (nat_lit 4225) (nat_lit 0)
        (@Arith.Scl.Pack.atomM (nat_lit 12) (nat_lit 2197) cert727 (nat_lit 169) cert723 cert726 cert739)
        (@Arith.Scl.Pack.zeroP cert743) (@Arith.Scl.RealTerm.weaken cert723 (@Arith.Scl.RealTerm.zero)
        (@Arith.Scl.chainSW cert723 cert762 (@Arith.Scl.RealTerm.zero) (@hi) (@Arith.Scl.Pack.concludeLE (nat_lit 8)
        (nat_lit 81) cert788 (nat_lit 477) cert762 (@Arith.Scl.RealTerm.zero) (nat_lit 171) (nat_lit 0)
        (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit 81) cert788 (nat_lit 9) cert762 cert787 cert796) cert799 (nat_lit 0)
        cert355 false (@Arith.Scl.Pack.sum cert798 (nat_lit 163) (nat_lit 314) false false (@Arith.Scl.Pack.ofLE cert798
        (@Arith.Scl.RealTerm.zero) cert785 (nat_lit 0) (nat_lit 163) cert799 (@Arith.Scl.Pack.atomP (nat_lit 8) (nat_lit
        81) cert788 (nat_lit 1) cert785 cert786 cert800) cert831) (@Arith.Scl.Pack.ofEq cert798 cert762 cert833 (nat_lit
        153) (nat_lit 161) (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit 81) cert788 (nat_lit 9) cert762 cert787 cert796)
        (@Arith.Scl.Pack.atomM (nat_lit 8) (nat_lit 81) cert788 (nat_lit 1) cert785 cert786 cert800) cert837))))));
      let cert849 := (@Arith.Scl.RealTerm.scale (nat_lit 3) cert147);
      let cert857 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4));
      let cert858 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@v (@i)) cert857);
      let cert862 := (@Arith.Scl.Pack.Env.mk (nat_lit 4) (nat_lit 5) cert858);
      let cert863 := (@Arith.Scl.Pack.zeroP cert862);
      let cert864 := (@Arith.Scl.Pack.full (nat_lit 4) (nat_lit 5) cert858);
      let cert871 := (@Arith.Scl.Pack.zeroM cert743);
      let cert914 := (@Arith.Scl.Rules.L true cert760);
      let cert915 := (@Arith.Scl.Rules.L true cert784);
      let cert916 := (@Arith.Scl.Rules.L true cert785);
      let cert923 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 (5 : ℝ) (@S));
      let cert924 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert923 cert44);
      let cert925 := (@Arith.Scl.Rules.L true cert632);
      let cert926 := (@Arith.Scl.Rules.L true cert633);
      let cert927 := (@_root_.Neg.neg ℝ (@_root_.Real.instNeg) cert924);
      let cert928 := (@Arith.Scl.Rules.L true (1 : ℝ));
      let cert929 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4758933808));
      let cert930 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit 1) (1 : ℝ) cert929);
      let cert931 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit 4758933809) cert928 cert930);
      let cert932 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit 22647450998443248481) cert147 cert931);
      let cert933 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit 107777720244162381564018794129) cert927
        cert932);
      let cert934 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit 512907036726888092510967337291908807361)
        (@v (@i)) cert933);
      let cert935 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        2440890637953592442809962164733171325495130968049) cert723 cert934);
      let cert936 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        11616036981028929649095227907759516484688122428731284868641) cert762 cert935);
      let cert937 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        55279951115612864914161786350797096440475136646820504537385778783569) cert926 cert936);
      let cert938 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        263073628323957330595354407960643036349610683812448991397403087128921407784321) cert925 cert937);
      let cert939 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        1251949984087180545243622190381082887064578227182672520249051706138796829208680987008689) cert114 cert938);
      let cert940 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        5957947106449495500246927783427169945282950091664903075588449264533053077103190665371139858866401) cert924
        cert939);
      let cert941 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        28353475917116226087118472476932988941795711262483756345125953774867530886617857839207923007226804133051409)
        cert136 cert940);
      let cert942 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        134932315144631690108475878058912373702534743498236021384138173782588267232677469334162270579760589519799284625186881)
        cert785 cert941);
      let cert943 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        642133956468430474910036733555519388981435099830898334026622131541476720460315678406905548154228700591543890496815740934159729)
        cert916 cert942);
      let cert944 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        3055872995344548028215300044749285998778773569924552264641067167860378850785038324783394072180836509563236519992690236374957977344377761)
        cert87 cert943);
      let cert945 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        14542697313555269215298077314036590068198638253469577351387889794970635104549485075172416651871569227262038098456717998748989119338415362890621649)
        cert84 cert944);
      let cert946 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        69207733919531644658778920142464638738624115312197083210460501818451833561242794237778920108826193921501317608991746007425384024592720582945183334453431041)
        cert80 cert945);
      let cert947 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        329355024793935229212037271722486065880209416501929289361446744562936410772639205555796487973402933557822912407477862476677425079442785437468021764033787517064965169)
        cert148 cert946);
      let cert948 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        1567378762655891620453328602168258604448729936191193808869532933853545013543024527478380542540089113288104114290791984159312672197624782499499424129208211633282627192161498721)
        cert137 cert947);
      let cert949 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        7459051785111709265615141391445236579366218700450684905100704348954596019453262299933114680461792819099589827010450030801945517923410906933139335064519342742055804197120096051477158289)
        cert128 cert948);
      let cert950 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        35497133723249916065914457550064039729549409966062807932089698475953360802912951654496797891523857579566458965792492047888469908221735637603469284146320296509628132758358925532702052972766692801)
        cert126 cert949);
      let cert951 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        168928509798168074922492584536895068784071903423497839285495042097830222232157831312567298368212800365499729134721064885060086507515544794451321712016951362002574015001294718074489135015808370639795809009)
        cert124 cert950);
      let cert952 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        803919596582489818013095015104420550721900301889066712414190759141242530122599350457495362792278426565944218159566391465995144677080458715368350500053231417742647425014534612617809725029896204502927236349436885281)
        cert125 cert951);
      let cert953 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        3825800147894051652340775072109792624184850703387186145164372415052634882869138963853614299452894448325995707807632257127653367833604582393795151083265379293596487292068461084387612695973766583369758464530268931475405365329)
        cert915 cert952);
      let cert954 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        18206729670290202558316828479927705079212117077966710963599113748260964658618700337802194016512229593046984427474626416683770841016053933491157896310414587639504860577863456997093012119667195970672760705017024121860610845044174508161)
        cert123 cert953);
      let cert955 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        86644621379267467796232249186782033577243567044802069781202790739035819668854676277206581859557553672321605517405508144000918716919662975858508715308948339924433185023825682489083550093930972733063173394472192014090996935872782165383329315249)
        cert122 cert954);
      let cert956 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        412336018049800164149308373471089775504517624237266787594943193533149658284139703243348658488774531952543396017942010669310812609009884472698607925604910135100809589371436510919798979967753231851631467999783008286197449720640387969734955323319285353441)
        cert120 cert955);
      let cert957 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        1962279816965628246863893342478367816722668954219086753238396961139336071065189362243998885257023967087109550849460205175621944854280637232309542724396563618338000378131136270713229053252254584827744664872468962796912191525133147440048547657248673170208889386769)
        cert118 cert956);
      let cert958 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        9338359763676060054925980248890320454139024862947885143090247535328845588405356298970114402407963011694148889624300839810344055969369702898902070024460775726728082388943048634283362285083215749212012526880967220357388629053239408579028834047428454670098295295036271373121)
        cert914 cert957);
      let cert959 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        44440635999963252319301644398910380742046439406574282012500981734055365203602748487859989310217086187172747518312894574560539475874821747545870370019491842600292816230478561921222369264678011807366311523105356223579529809753620682457904966734157582438154718832813741718844380747889)
        cert113 cert958);
      let cert960 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        211490045153687644219922258799270093674387308340016247539191482619887524145267288384200529186770680585603290288320080631528822629019829066244505282217099718750239956459048364576605127700758659888976735154932364401381187411959843425910577165500202834198639143026366334065602295950797667479201)
        cert111 cert959);
      let cert961 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        1006467126148820731103751468751494193309638799019810988023571399164618634432216326033324879782614267368767416814727789530988585367206729074751876848022042329484908155655653186149764112657902821495183571343246482058040979071340909829912232283602303664025525239538961325604183190148274820285109443206609)
        cert106 cert960);
      let cert962 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        4789710434276690942729740751374892735808421686233534571695068020409937975990885792761756631078343607386992730537203166730857832097082782886139995018256452019014846977209522509546682973102578588249921028326739227286323115610065678754389761717096279217015649101424786625161204735426100765278206348541096942343681)
        cert89 cert961);
      let cert963 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        22793914920999416988000646011523040274187202909545557542809993640883555873536056675031691113868669520912981852190722882457343340739252625748658219799472201745676066152803849147428234864502498868702039323284166007459418398174957219334798444198943376473959820590850887141090667290590170952923229482950664064865867208410929)
        cert86 cert962);
      let cert964 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4758933808) (nat_lit
        108474732357013689573485221618077999943298109921379522616233443600675758678711268491348440988234480168920621883393871841476184224565036374067313538589461461243166650776698797853032052297873475831250386882824498527267172410551427808221000806298951556378542598317374642893379729703559992110956104167879504297291544508211219183198561)
        cert83 cert963);
      let cert1185 := (@Arith.Scl.Pack.full (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964);
      let cert1186 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        108474732357013689573485221618077999943298109921379522616233443600675758678711268491348440988234480168920621883393871841476184224565036374067313538589461461243166650776698797853032052297873475831250386882824498527267172410551427808221000806298951556378542598317374642893379729703559992110956104167879504297291544508211219183198561)
        cert83 cert963 cert1185);
      let cert1187 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        22793914920999416988000646011523040274187202909545557542809993640883555873536056675031691113868669520912981852190722882457343340739252625748658219799472201745676066152803849147428234864502498868702039323284166007459418398174957219334798444198943376473959820590850887141090667290590170952923229482950664064865867208410929)
        cert86 cert962 cert1186);
      let cert1188 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        4789710434276690942729740751374892735808421686233534571695068020409937975990885792761756631078343607386992730537203166730857832097082782886139995018256452019014846977209522509546682973102578588249921028326739227286323115610065678754389761717096279217015649101424786625161204735426100765278206348541096942343681)
        cert89 cert961 cert1187);
      let cert1189 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1006467126148820731103751468751494193309638799019810988023571399164618634432216326033324879782614267368767416814727789530988585367206729074751876848022042329484908155655653186149764112657902821495183571343246482058040979071340909829912232283602303664025525239538961325604183190148274820285109443206609)
        cert106 cert960 cert1188);
      let cert1190 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        211490045153687644219922258799270093674387308340016247539191482619887524145267288384200529186770680585603290288320080631528822629019829066244505282217099718750239956459048364576605127700758659888976735154932364401381187411959843425910577165500202834198639143026366334065602295950797667479201)
        cert111 cert959 cert1189);
      let cert1191 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        44440635999963252319301644398910380742046439406574282012500981734055365203602748487859989310217086187172747518312894574560539475874821747545870370019491842600292816230478561921222369264678011807366311523105356223579529809753620682457904966734157582438154718832813741718844380747889)
        cert113 cert958 cert1190);
      let cert1192 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        9338359763676060054925980248890320454139024862947885143090247535328845588405356298970114402407963011694148889624300839810344055969369702898902070024460775726728082388943048634283362285083215749212012526880967220357388629053239408579028834047428454670098295295036271373121)
        cert914 cert957 cert1191);
      let cert1193 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1962279816965628246863893342478367816722668954219086753238396961139336071065189362243998885257023967087109550849460205175621944854280637232309542724396563618338000378131136270713229053252254584827744664872468962796912191525133147440048547657248673170208889386769)
        cert118 cert956 cert1192);
      let cert1194 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        412336018049800164149308373471089775504517624237266787594943193533149658284139703243348658488774531952543396017942010669310812609009884472698607925604910135100809589371436510919798979967753231851631467999783008286197449720640387969734955323319285353441)
        cert120 cert955 cert1193);
      let cert1195 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        86644621379267467796232249186782033577243567044802069781202790739035819668854676277206581859557553672321605517405508144000918716919662975858508715308948339924433185023825682489083550093930972733063173394472192014090996935872782165383329315249)
        cert122 cert954 cert1194);
      let cert1196 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        18206729670290202558316828479927705079212117077966710963599113748260964658618700337802194016512229593046984427474626416683770841016053933491157896310414587639504860577863456997093012119667195970672760705017024121860610845044174508161)
        cert123 cert953 cert1195);
      let cert1197 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        3825800147894051652340775072109792624184850703387186145164372415052634882869138963853614299452894448325995707807632257127653367833604582393795151083265379293596487292068461084387612695973766583369758464530268931475405365329)
        cert915 cert952 cert1196);
      let cert1198 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        803919596582489818013095015104420550721900301889066712414190759141242530122599350457495362792278426565944218159566391465995144677080458715368350500053231417742647425014534612617809725029896204502927236349436885281)
        cert125 cert951 cert1197);
      let cert1199 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        168928509798168074922492584536895068784071903423497839285495042097830222232157831312567298368212800365499729134721064885060086507515544794451321712016951362002574015001294718074489135015808370639795809009)
        cert124 cert950 cert1198);
      let cert1200 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        35497133723249916065914457550064039729549409966062807932089698475953360802912951654496797891523857579566458965792492047888469908221735637603469284146320296509628132758358925532702052972766692801)
        cert126 cert949 cert1199);
      let cert1201 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        7459051785111709265615141391445236579366218700450684905100704348954596019453262299933114680461792819099589827010450030801945517923410906933139335064519342742055804197120096051477158289)
        cert128 cert948 cert1200);
      let cert1202 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1567378762655891620453328602168258604448729936191193808869532933853545013543024527478380542540089113288104114290791984159312672197624782499499424129208211633282627192161498721)
        cert137 cert947 cert1201);
      let cert1203 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        329355024793935229212037271722486065880209416501929289361446744562936410772639205555796487973402933557822912407477862476677425079442785437468021764033787517064965169)
        cert148 cert946 cert1202);
      let cert1204 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        69207733919531644658778920142464638738624115312197083210460501818451833561242794237778920108826193921501317608991746007425384024592720582945183334453431041)
        cert80 cert945 cert1203);
      let cert1205 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        14542697313555269215298077314036590068198638253469577351387889794970635104549485075172416651871569227262038098456717998748989119338415362890621649)
        cert84 cert944 cert1204);
      let cert1206 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        3055872995344548028215300044749285998778773569924552264641067167860378850785038324783394072180836509563236519992690236374957977344377761)
        cert87 cert943 cert1205);
      let cert1207 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        642133956468430474910036733555519388981435099830898334026622131541476720460315678406905548154228700591543890496815740934159729)
        cert916 cert942 cert1206);
      let cert1208 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        134932315144631690108475878058912373702534743498236021384138173782588267232677469334162270579760589519799284625186881)
        cert785 cert941 cert1207);
      let cert1209 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        28353475917116226087118472476932988941795711262483756345125953774867530886617857839207923007226804133051409)
        cert136 cert940 cert1208);
      let cert1210 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        5957947106449495500246927783427169945282950091664903075588449264533053077103190665371139858866401) cert924
        cert939 cert1209);
      let cert1211 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 1251949984087180545243622190381082887064578227182672520249051706138796829208680987008689)
        cert114 cert938 cert1210);
      let cert1212 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 263073628323957330595354407960643036349610683812448991397403087128921407784321) cert925 cert937
        cert1211);
      let cert1213 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 55279951115612864914161786350797096440475136646820504537385778783569) cert926 cert936 cert1212);
      let cert1214 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 11616036981028929649095227907759516484688122428731284868641) cert762 cert935 cert1213);
      let cert1215 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 2440890637953592442809962164733171325495130968049) cert723 cert934 cert1214);
      let cert1216 := (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 512907036726888092510967337291908807361) (@v (@i)) cert933 cert1215);
      let cert1217 := (@Arith.Scl.Pack.Env.mk (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964);
      let cert1220 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 512907036726888092510967337291908807361) (@v (@i)) cert933 cert1215);
      let cert1221 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 107777720244162381564018794129) cert927 cert932 cert1220);
      let cert1222 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 22647450998443248481) cert147 cert931 cert1221);
      let cert1223 := (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 4758933809) cert928 cert930 cert1222);
      let cert1224 := (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 1251949984087180545243622190381082887064578227182672520249051706138796829208680987008689)
        cert114 cert938 cert1210);
      let cert1228 := (@Arith.Scl.Pack.zeroM cert1217);
      let cert1229 := (@Arith.Scl.Pack.tail (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 4758933809) cert928 cert930 cert1222);
      let cert1230 := (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 1) (1 : ℝ) cert929 cert1229);
      let cert1276 := (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        69207733919531644658778920142464638738624115312197083210460501818451833561242794237778920108826193921501317608991746007425384024592720582945183334453431041)
        cert80 cert945 cert1203);
      let cert1297 := (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 22647450998443248481) cert147 cert931 cert1221);
      let cert1311 := (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        69207733919531644658778920142464638738624115312197083210460501818451833561242794237778920108826193921501317608991746007425384024592720582945183334453431041)
        cert80 cert945 cert1203);
      let cert1321 := (@Arith.Scl.RealTerm.scale (nat_lit 5) cert124);
      let cert1329 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert923 (1 : ℝ));
      let cert1330 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert44 cert1329);
      let cert1332 := (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert44 (1 : ℝ));
      let cert1334 := (@Arith.Scl.Monomial.Proof.single cert44);
      let cert1335 := (@Arith.Scl.Monomial.Proof.single cert923);
      let cert1402 := (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 1251949984087180545243622190381082887064578227182672520249051706138796829208680987008689)
        cert114 cert938 cert1210);
      let cert1416 := (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        329355024793935229212037271722486065880209416501929289361446744562936410772639205555796487973402933557822912407477862476677425079442785437468021764033787517064965169)
        cert148 cert946 cert1202);
      let cert1441 := (@Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ));
      let cert1446 := (@Arith.Scl.Pack.scaleP cert1217 (1 : ℝ) (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065993406097699)
        (nat_lit 1048576) cert1230);
      let cert1502 := (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        86644621379267467796232249186782033577243567044802069781202790739035819668854676277206581859557553672321605517405508144000918716919662975858508715308948339924433185023825682489083550093930972733063173394472192014090996935872782165383329315249)
        cert122 cert954 cert1194);
      (@_root_.Classical.byContradiction cert48 (@fun (xarg1 : (@_root_.Not cert48)) => let cert582 :=
        (@Arith.Scl.Asym.realNLe (@u (@i)) cert47 (@xarg1));
      let cert586 := (@Arith.Scl.liftLt true cert47 (@u (@i)) cert582 cert585);
      let cert707 := ((cert679).1 cert647 (@Arith.Scl.chainWS (@Arith.Scl.RealTerm.zero) cert47 (@u (@i)) ((cert597).1
        ((cert506).1 ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit 10) (@Arith.Scl.Rules.powEven (nat_lit 5)))).1
        (cert700).1) cert704) cert582));
      let cert708 := ((((((((cert683).2).2).2).2).2).2).1 cert707);
      (@Arith.Scl.Pack.finish (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit
        324754108856722841676970485786491723296362081124656985164334154328505488859715660682904769697317950930608)
        (@Arith.Scl.Pack.sum cert314 (nat_lit
        283176011477389814195779025989754141430085013379929145603574545498436625359501219679217829645875030172912)
        (nat_lit
        41578097379333027481191459796737581866277067744727839560759608830068863500214441003686940051442920757696) true
        true (@Arith.Scl.Pack.sum cert314 (nat_lit
        194080132169153825099344059686706063006927770424429006505000298322160880192416752619843723938450141673264)
        (nat_lit
        89095879308235989096434966303048078423157242955500139098574247176275745167084467059374105707424888499648) true
        false (@Arith.Scl.Pack.sum cert314 (nat_lit
        91100432457064226506091171938734646658581681193405148787525896580911022048300070174569993581846611893848)
        (nat_lit
        102979699712089598593252887747971416348346089231023857717474401741249858144116682445273730356603529779416) true
        false (@Arith.Scl.Pack.sum cert314 (nat_lit
        47332131777814543111355437743230103704030824580925657988629009526349068302803412201873980381899439492406)
        (nat_lit
        43768300679249683394735734195504542954550856612479490798896887054561953745496657972696013199947172401442) false
        true (@Arith.Scl.Pack.mul cert314 (nat_lit
        15777377259271514370451812581076701234676941526975219329543003175449689434267804067291326793966479830802) false
        (nat_lit 2) (@Arith.Scl.Pack.ofLE cert314 cert319 cert320 (nat_lit
        11025602461185034748292207850775953568703650902380329743233566967943087584743432924419606377885287513106)
        (nat_lit 4751774798086479622159604730300747665973290624594889586309436207506601849524371142871720416081192317696)
        (@Arith.Scl.Pack.scaleM cert314 cert147 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350804520686049) (nat_lit
        594) cert345) (@Arith.Scl.Pack.scaleP cert314 cert120 (nat_lit
        18561620305025311024060955977737295570208166502323787446521235185572663474704574776842657875317157491) (nat_lit
        256) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 78673883963837089367833375307069571961393) cert120 cert163 cert337)) cert357)) (@Arith.Scl.Pack.mul
        cert314 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350805745196099) true
        (nat_lit 2357) (@Arith.Scl.Pack.ofLT cert314 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350805745196099)
        (@Arith.Scl.Pack.zeroM cert314) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1) (1 : ℝ) cert154 cert365) (@Arith.Scl.Rules.one_rule)))) (@Arith.Scl.Pack.sum cert314 (nat_lit
        87536601358499366789471468391009085909101713224958981597793774109123907490993315945392026402781739491352)
        (nat_lit
        15443098353590231803781419356962330439244376006064876119680627632125950653123366499881703953821790288064) false
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        37123240610050622048121911955474591140416333004647574893042313023377399275230413886934701612714902244) false
        (nat_lit 2357) (@Arith.Scl.Pack.ofEqRev cert314 (1 : ℝ) cert147 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350805745196097) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350806969706147)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1) (1 : ℝ) cert154 cert365) cert373 cert376)) (@Arith.Scl.Pack.sum cert314 (nat_lit
        13067210954546991992701616991811956606257730693551679691531504970097915602112845550806271757892533030720)
        (nat_lit 2375887399043239811079802365150373832986645312513196428149122662028035051010520949075432195929257257344)
        false false (@Arith.Scl.Pack.mul cert314 (nat_lit
        204175171164796749885962765497061821972777042086744995180179765157779931283013211731347996217070828605) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert314 cert379 cert123 (nat_lit
        185613550859771438861901809519324526402568875584421207733658608646091167396122118414906202117577451050) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688763886891093316441794099493377555)
        (@Arith.Scl.Pack.scaleM cert314 cert80 (nat_lit
        18561355085977143886190180951932452640256887558442120773365860864609116739612211841490620211757745105) (nat_lit
        10) (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 265219048167137870775025804842929951278943881666673155295647079582898002995101976730593987450993) cert80
        cert175 cert325)) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 64249275886372974443293748181457) cert123 cert161 cert339) ((cert385).2).1)) (@Arith.Scl.Pack.mul
        cert314 (nat_lit
        37123240610050622048121911955474591140416333008018694189830041594188047672039389829303628061394644646) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert314 cert391 cert118 (nat_lit
        18561620305025311024060955977737295570208166505694906740555849860952796766175589583715991724004423299) (nat_lit
        18561620305025311024060955977737295570208166502323787449274191733235250905863800245587636337390221347)
        (@Arith.Scl.Pack.negM cert314 cert113 (nat_lit
        18561620305025311024060955977737295570208166505694906740555849860952796766175589583715991724004423299)
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 3371119294034693349264097128560382640248640918259227201) cert113 cert166 cert334))
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 2753035221546551268248593302120285531645025249) cert118 cert164 cert336) (cert397).1)))))
        (@Arith.Scl.Pack.sum cert314 (nat_lit
        17819257336938794764040895347242849974141547266570054069993933677690747964616015352677688820602228212928)
        (nat_lit
        71276621971297194332394070955805228449015695688930085028580313498584997202468451706696416886822660286720) false
        false (@Arith.Scl.Pack.sum cert314 (nat_lit
        8315707740765835519721685887935368100554542157694659584547551914607844808822700095708171939776232579264) (nat_lit
        9503549596172959244319209459307481873587005108875394485446381763082903155793315256969516880825995633664) false
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        129932933449466179995651341998990126571164721213979056008555498665747575137854688995440186559003634051) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEq cert314 cert111 cert405 (nat_lit
        18561620305025311024060955977737295570208048536746331290496785713137879924145476722775698160607751505) (nat_lit
        111371313144440868971590386021252831000956672677232724718058712952609695213709212272664488398395882546)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 117965577456156024370798550819713469730220691652645137444593) cert111 cert167 cert333)
        (@Arith.Scl.Pack.scaleP cert314 cert80 (nat_lit
        18561885524073478161931731003542138500159445446205454119676452158768282535618202045444081399732647091) (nat_lit
        6) cert407) ((cert410).2).1)) (@Arith.Scl.Pack.mul cert314 (nat_lit
        37123240610050622048121911950419851068699238706544509708774928762042590452317637722537175315726545444) false
        (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert314 cert89 cert106 (nat_lit
        18561620305025311024060955972682555494363102752297454501446418561519657368432818116068813215382706497) (nat_lit
        18561620305025311024060955977737295574336135954247055207328510200522933083884819606468362100343838947)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 5054740075845063750026332945074737950169042269182388827398537590362489601) cert89 cert170 cert330)
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 4127969451923267760807353688834233446269612663001011294598642849) cert106 cert168 cert332) cert420)))
        (@Arith.Scl.Pack.sum cert314 (nat_lit
        23758873988492122155689003831151462083153782849694950161459869956655211865130553691197733734910324926208)
        (nat_lit
        47517747982805072176705067124653766365861912839235134867120443541929785337337898015498683151912335360512) false
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        92808101517547352170660171215435398762319464256620899068202617018184421348166225356241147401993456743) false
        (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert314 cert426 cert89 (nat_lit
        74246481212522041146599215232643363116266234004270778676606722556326679441368629585375259005885771044) (nat_lit
        18561620305025311024060955982792035646053230252350120391595894461857741906797595770865888396107685699)
        (@Arith.Scl.Pack.addM cert314 cert425 cert83 (nat_lit
        55684860915075933053614127879345978523765893389380017311492509013107304513921113408492710209988086947) (nat_lit
        18561620297446108092985087353297384592500340614890761365114213543219374927447516176882548795897684097)
        (@Arith.Scl.Pack.scaleM cert314 cert86 (nat_lit
        18561620305025311017871375959781992841255297796460005770497503004369101504640371136164236736662695649) (nat_lit
        3) (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 6189580017955302728952868705863781676023653507319598132974835807303114069082500449) cert86 cert172
        cert328)) (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 7579202931075868624439910977707825887433026081406942968469324710167690766584802009847512001) cert83
        cert174 cert326)) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 5054740075845063750026332945074737950169042269182388827398537590362489601) cert89 cert170 cert330)
        cert434)) (@Arith.Scl.Pack.sum cert314 (nat_lit
        28510648788518877737711225835594158491675546913672721845042662295575294009501631765174642441739557833728)
        (nat_lit
        19007099194286194438993841289059607874186365925562413022077781246354491327836266250324040710172777526784) false
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        37123240610050622054311491973429893869369201710511356569065966530696997408205249694237815679348382596) false
        (nat_lit 767) (@Arith.Scl.Pack.ofEqRev cert314 cert147 cert86 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350804520686049) (nat_lit
        18561620305025311030250535995692598299161035208187569122544810019008297770590042750770464874827696547) cert345
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 6189580017955302728952868705863781676023653507319598132974835807303114069082500449) cert86 cert172
        cert328) cert439)) (@Arith.Scl.Pack.mul cert314 (nat_lit
        74246481227680447027319692535389093258540491896728175867491332993572231749360415040328284024112412214) false
        (nat_lit 255) (@Arith.Scl.Pack.ofEqRev cert314 cert442 cert83 (nat_lit
        55684860915075933072182867933211886710624499506971362339563233513414207401577517330276131208519704115) (nat_lit
        18561620312604513955136824602177206547915992389756813527928099480158024347782897710052152815592708099)
        (@Arith.Scl.Pack.scaleM cert314 cert120 (nat_lit
        18561620305025311024060955977737295570208166502323787446521077837804735800525839110092043736173234705) (nat_lit
        3) (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 78673883963837089367833375307069571961393) cert120 cert163 cert337)) (@Arith.Scl.Pack.atomP (nat_lit
        34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 7579202931075868624439910977707825887433026081406942968469324710167690766584802009847512001) cert83
        cert174 cert326) cert447)))))) (@Arith.Scl.Pack.sum cert314 (nat_lit
        22570998186987108992553040875534591202383905246348281215698138816278614352464382422952015391264903524672)
        (nat_lit
        19007099192345918488638418921202990663893162498379558345061470013790249147750058580734924660178017233024) true
        false (@Arith.Scl.Pack.sum cert314 (nat_lit
        13067448590814163610120139786767233102292332402221276586037226950160287792630676782012154378940312643904)
        (nat_lit 9503549596172945382432901088767358100091572844127004629660911866118326559833705640939861012324590880768)
        false true (@Arith.Scl.Pack.sum cert314 (nat_lit
        9503617492249290031614127867207535120957348479131129294179905275295423674102731859433067753185075287040) (nat_lit
        3563831098564873578506011919559697981334983923090147291857321674864864118527944922579086625755237356864) false
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        37123505829098789185992686981279434066239642496605973805390254981622748726963796325910420910879200340) false
        (nat_lit 255) (@Arith.Scl.Pack.ofLE cert314 cert106 cert80 (nat_lit
        18561620305025311024060955977737295566080197050400519685713802822854466191345594280466339511146553249) (nat_lit
        18561885524073478161931731003542138500159445446205454119676452158768282535618202045444081399732647091)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 4127969451923267760807353688834233446269612663001011294598642849) cert106 cert168 cert332) cert407
        cert493)) (@Arith.Scl.Pack.mul cert314 (nat_lit
        55684860915076149664156436243120280958359123798283551435270651169763501851999139415298228527425583701) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert314 cert496 cert84 (nat_lit
        37123240610050622048121911955474591140416333004647574893042313023377335025954527513960258317742175746) (nat_lit
        18561620305025527616034524287645689817942790793635976542228338146386166826044611901337970209683407955)
        (@Arith.Scl.Pack.addM cert314 cert123 cert148 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688635388339320570492907511997014641) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350805745161105)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 64249275886372974443293748181457) cert123 cert161 cert339) (@Arith.Scl.Pack.atomM (nat_lit 34992)
        (nat_lit 9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049)
        cert176 (nat_lit 34993) cert148 cert155 cert364)) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 216591973568309908394247734624291312189095707181634697467188429404957870619403938211857) cert84 cert173
        cert327) cert545))) (@Arith.Scl.Pack.sum cert314 (nat_lit
        3563831098564859716619703547725560749479975518027378914464937892020566484529944928383787071902870012352) (nat_lit
        5939718497608085665813197541041797350611597326099625715195973974097760075303760712556073940421720868416) false
        true (@Arith.Scl.Pack.mul cert314 (nat_lit
        55684860915075933072182867933211886710624617469177795538514654562821351320780389505996672998482343943) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEq cert314 cert113 cert549 (nat_lit
        18561620305025311024060955977737295570208166498952668152486463162424602509054824303218709887485968897) (nat_lit
        37123240610050622048121911955474591140416450970225127386028191400396748811725565202777963110996375046)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 3371119294034693349264097128560382640248640918259227201) cert113 cert166 cert334) (@Arith.Scl.Pack.addP
        cert314 cert114 cert111 (nat_lit
        18561620305025311024060955977737295570208166502323883783482664090157229460640628038618959660113734355) (nat_lit
        18561620305025311024060955977737295570208284467901243602545527310239519351084937164159003450882640691)
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 96336961507578468529823025421095151608854368538257) cert114 cert165 cert335) (@Arith.Scl.Pack.atomP
        (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 117965577456156024370798550819713469730220691652645137444593) cert111 cert167 cert333)) cert574))
        (@Arith.Scl.Pack.sum cert314 (nat_lit
        2375887399043239811079791044797127494022433813323444985135182256517201521657486668754107622755964326144) (nat_lit
        3563831098564845854733406496244669856589163512776180730060791717580558553646274043801966317665756542272) true
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        37123240610050622048121735074955117094100528333178827892737222758081273775898229199282931605561942596) true
        (nat_lit 63) (@Arith.Scl.Pack.ofLT cert314 cert87 cert126 (nat_lit
        18561620305025311024060779097217821523892361830855040446216066246392574138282969786441451251146588305) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615259412841480354415354291)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 176880519474046315804671468747000305090265296125499332237157025899554598607793) cert87 cert171 cert329)
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 52469374129548670158193) cert126 cert159 cert341) cert586)) (@Arith.Scl.Pack.mul cert314 (nat_lit
        55684860915075716480209476503822966509205679887127823907199870587196227400723031934405723713527445973) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert314 cert589 cert87 (nat_lit
        37123240610050405456148343645566196892681708713335289460373623810211402263775587833912473353183642082) (nat_lit
        18561620305025311024061132858256769616523971173792534446826246776984825136947444100493250360343803891)
        (@Arith.Scl.Pack.addM cert314 cert84 cert114 (nat_lit
        18561620305025094432087387667828901322473542211011598350813974876991232449185801985596731401806984241) (nat_lit
        18561620305025311024060955977737295570208166502323691109559648933220169814589785848315741951376657841)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 216591973568309908394247734624291312189095707181634697467188429404957870619403938211857) cert84 cert173
        cert327) (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 96336961507578468529823025421095151608854368538257) cert114 cert165 cert335)) (@Arith.Scl.Pack.atomP
        (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 176880519474046315804671468747000305090265296125499332237157025899554598607793) cert87 cert171 cert329)
        cert605))))) (@Arith.Scl.Pack.sum cert314 (nat_lit
        7127662197129719433239407095451121498959935936892334379287929846309481379558821603281148643077281349376) (nat_lit
        11879436995216199055399011825751869164933226561487223965773540167480767768191236977453776017100735883648) false
        false (@Arith.Scl.Pack.sum cert314 (nat_lit
        3563831098564859716619703547725560749479967968446167189555867795921361454944331394245568871397044521280) (nat_lit
        3563831098564859716619703547725560749479967968446167189732062050388119924614490209035579771680236828096) false
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        55684860915075933072182867933211886710624499506971362336810434311271272733505178035087013615578820645) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert314 cert611 cert128 (nat_lit
        37123240610050622048121911955474591140416333004647574890289277799582573095889971090120237949731642146) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206944966775665847178499)
        (@Arith.Scl.Pack.addM cert314 cert122 cert118 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156509440424726523357448773172675631471297) (nat_lit
        18561620305025311024060955977737295570208166502323787443768121290142148369366613641347065274100170849)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 2248274911091849494694178130113724801) cert122 cert162 cert338) (@Arith.Scl.Pack.atomM (nat_lit 34992)
        (nat_lit 9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049)
        cert176 (nat_lit 2753035221546551268248593302120285531645025249) cert118 cert164 cert336)) (@Arith.Scl.Pack.atomP
        (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1499424860101982401) cert128 cert158 cert342) cert648)) (@Arith.Scl.Pack.mul cert314 (nat_lit
        55684860915075933072182867933211886710624499506971362339563469537314373822101409516180933932503700439) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEq cert314 cert125 cert651 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699635779146134552054190899548449) (nat_lit
        37123240610050622048121911955474591140416333004647574893042313025625674186322263381628879741604151990)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1836060808915296614845647649) cert125 cert160 cert340) (@Arith.Scl.Pack.addP cert314 cert148 cert122
        (nat_lit 18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350805745231091)
        (nat_lit 18561620305025311024060955977737295570208166502323787446521156513936974548707056438161528935858920899)
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 34993) cert148 cert155 cert364) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 2248274911091849494694178130113724801) cert122 cert162 cert338)) cert670))) (@Arith.Scl.Pack.sum cert314
        (nat_lit 3563831098564859716619703547725560749479967968446167189732062050244230330422116375009826614895589910848)
        (nat_lit 8315605896651339338779308278026308415453258593041056776041478117236537437769120602443949402205145972800)
        false false (@Arith.Scl.Pack.mul cert314 (nat_lit
        55684860915075933072182867933211886710624499506971362339563469535066098912845568359528540857743592357) false
        (nat_lit 63) (@Arith.Scl.Pack.ofEqRev cert314 cert674 cert137 (nat_lit
        37123240610050622048121911955474591140416333004647574893042313023377399275230361416061147202718251602) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467393655025340755)
        (@Arith.Scl.Pack.addM cert314 cert128 cert126 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206941967925945643213697) (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615154474093221257075037905)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1499424860101982401) cert128 cert158 cert342) (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 52469374129548670158193) cert126 cert159 cert341)) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 42849280144657) cert137 cert157 cert343) cert708)) (@Arith.Scl.Pack.sum cert314 (nat_lit
        2375887399043239811079802365150383077788887305955605044785276569581336613618325138004665001761245606144) (nat_lit
        5939718497608099527699505912875925337664371287085451731256201547655200824150795464439284400443900366656) false
        false (@Arith.Scl.Pack.mul cert314 (nat_lit
        37123240610050622048121911955474735590451364155556328824769946399708384587786330281322890652519462596) false
        (nat_lit 63) (@Arith.Scl.Pack.ofLE cert314 cert137 cert92 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467307956465051441) (nat_lit
        18561620305025311024060955977737440020243197653232541378248789888019684950171123337855582696054411155)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 42849280144657) cert137 cert157 cert343) (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 144450035031150908753931727633376330985312555916394388231890309215057) cert92 cert169 cert331)
        (@Arith.Scl.Rules.compareLe true false true (nat_lit 0) (nat_lit 0) cert136 (@v (@i)) cert707
        (@Arith.Scl.Pack.concludeLE (nat_lit 12) (nat_lit 2197) cert727 (nat_lit 17562) cert136 cert736 (nat_lit 4395)
        (nat_lit 4407) cert742 (@Arith.Scl.Pack.negM cert743 (@v (@i)) (nat_lit 4407) cert744) (nat_lit 0) cert355 false
        (@Arith.Scl.Pack.sum cert743 (nat_lit 13337) (nat_lit 4225) false false cert753 cert843))))) (@Arith.Scl.Pack.mul
        cert314 (nat_lit
        92808101525126555120304779888686333401005801360710183300878149182112512877356179131863818756935943229) false
        (nat_lit 63) (@Arith.Scl.Pack.ofLE cert314 cert92 (@Arith.Scl.RealTerm.add cert125 cert849) (nat_lit
        18561620305025311024060955977737151120173135351415033514793523135357714325059290549079118915435981041) (nat_lit
        74246481220101244096243823910949182280832666009295149786084626046754798552296888582784699841499962188)
        (@Arith.Scl.Pack.atomM (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 144450035031150908753931727633376330985312555916394388231890309215057) cert92 cert169 cert331)
        (@Arith.Scl.Pack.addP cert314 cert125 cert849 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699639451267752382647420590843747) (nat_lit
        55684860915075933072182867933211886710624499506971362339563469535066098912845620830402052420909118441)
        (@Arith.Scl.Pack.atomP (nat_lit 34992) (nat_lit
        9280810152512655512030477988868647785104083251161893723260578255844349818807603471733675402872598049) cert176
        (nat_lit 1836060808915296614845647649) cert125 cert160 cert340) (@Arith.Scl.Pack.scaleP cert314 cert147 (nat_lit
        18561620305025311024060955977737295570208166502323787446521156511688699637615206943467350806969706147) (nat_lit
        3) cert373)) (@Arith.Scl.Rules.compareLe true true false (nat_lit 0) (nat_lit 3) (@v (@i)) cert124
        (@Arith.Scl.Pack.concludeLT (nat_lit 4) (nat_lit 5) cert858 (nat_lit 9) (@Arith.Scl.RealTerm.zero) cert736
        (nat_lit 0) (nat_lit 11) cert863 (@Arith.Scl.Pack.negM cert862 (@v (@i)) (nat_lit 11) (@Arith.Scl.Pack.atomP
        (nat_lit 4) (nat_lit 5) cert858 (nat_lit 1) (@v (@i)) cert857 cert864)) (nat_lit 0) cert355 (@Arith.Scl.Pack.ofLT
        cert862 (@v (@i)) (@Arith.Scl.RealTerm.zero) (nat_lit 9) (nat_lit 0) (@Arith.Scl.Pack.atomM (nat_lit 4) (nat_lit
        5) cert858 (nat_lit 1) (@v (@i)) cert857 cert864) cert863 (@Arith.Scl.Pack.concludeLT (nat_lit 12) (nat_lit 2197)
        cert727 (nat_lit 21957) (@v (@i)) (@Arith.Scl.RealTerm.zero) (nat_lit 4407) (nat_lit 0) cert744 cert871 (nat_lit
        0) cert355 (@Arith.Scl.Pack.sum cert743 (nat_lit 4395) (nat_lit 17562) true false (@Arith.Scl.Pack.ofLT cert743
        (@Arith.Scl.RealTerm.zero) cert136 (nat_lit 0) (nat_lit 4395) cert871 cert742 cert707) (@Arith.Scl.Pack.sum
        cert743 (nat_lit 4225) (nat_lit 13337) false false cert843 cert753))))) (@Arith.Scl.Pack.concludeLE (nat_lit
        4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        2456676138648323354097115735847090025084105921402052641735330045119966048294684126277272141300447138799495679379657426367573533375217037312846710626764746032857500430669466171141381900725455239299530564162337773584239925902727993792821564766886044857693046401726663179681112738430865656000578508310260225742403433656885494222725630606234052283587747)
        cert736 (@Arith.Scl.RealTerm.scale (nat_lit 8) cert124) (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878894656770046309691816787200728701497290337)
        (nat_lit
        8259585139776299289393433777922065272468183332330421473578775471804009011565507586764072317093607022326662056291013637917025625193519997366391269464204429724261706818479898023623986161473385283042572735454280182015468782028096544373848098096764373797929175091776111078595346436811154970254740514439041347058919696726194258877562828882309512)
        cert1216 (@Arith.Scl.Pack.scaleM cert1217 cert124 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999670798908683025553715532713352309987252952998270184173160380321591931785022751933597753512068046731012262095546724741146886472013884824418304601394371281842564304880168382364962090774282359695353610288689)
        (nat_lit 8) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        168928509798168074922492584536895068784071903423497839285495042097830222232157831312567298368212800365499729134721064885060086507515544794451321712016951362002574015001294718074489135015808370639795809009)
        cert124 cert950 cert1198)) (nat_lit 4) cert355 true (@Arith.Scl.Pack.sum cert1217 (nat_lit
        1667054506956530830367333787835047381472824260842794116563005125576283436260547094755803692692313168465407271793021982433266359882659549920706116965795828945319176141912247294590553198132292415915853809665589269391684284875102447840748973401035057035925673282722220669472721733370611891184566266467384394111431074081250133812859312671050394127945953)
        (nat_lit
        789621631691792523729781948012042643611281660559258525172324919543682612034137031521468448608133970334088407586635443934307173492557487392140593660968917087538324288757218876550828702593162823383676754496748504192555641027625545952072591365850987821767373119004442510208391005060253764816012241842875831630972359575635360409866317935183658155641794)
        true true (@Arith.Scl.Pack.sum cert1217 (nat_lit
        1214362051636573834057929223569493253021092603676724386495440823616490276874150792116128016692949987693141278490613993434673338487737743770937925729365126411357561182661547519836245523812617672506971318806530679310597814355712212017551518390914516585293933945242277122256145542458262609711762271287756918600655071708965410785835593996942628243492411)
        (nat_lit
        452692455319956996309404564265554128451731657166069730067564301959793159386396302639675675999363180772265993302407988998593021394921806149768191236430702533961614959250699774754307674319674743408882490859058590081086470519390235823197455010120540450631739337479943547216576190912349281472803995179627475510776002372284723027023718674107765884453542)
        true false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        401539549859351714875277416458138088935604738401210128668759750828691518409058896889368466885914729331056184680022389605036166594219220480226815803680173359822158562617201893829862250324110192415655972158230463466228904803345378407420161761606369026758947975080682491556613038568312706932822111091728318567023096927452520135599877138104777265711520)
        (nat_lit
        812822501777222119182651807111355164085487865275514257826681072787798758465091895226759549807035258362085093810591603829637171893518523290711109925684953051535402620044345626006383273488507480091315346648300215844368909552366833610131356629308147558534985970161594630699532503889949902778940160196028600033631974781512890650235716858837850977780891)
        true true (@Arith.Scl.Pack.sum cert1217 (nat_lit
        400727583082600865997334305557165682386929481170542054255378115727160353499167938100544037992710525199119339839916645218347095473108946303232861854870475592967040843142832355919656090436917361091622184135144512384619630009153397681444725828628337529685256712868375435518335471934842491760008883826515545218616791071207370744896063530334137589929472)
        (nat_lit
        811966776750848877943110900972406548675257230668074413381635101531164909890958788824428893204204131936844840105744386689071121110274176993953948809697766855117719474369537910206159887192831324033788023085951081609274794191980725975435932978031497073691262212307056038277566633470215172813227265212773348406305856245149390703813607770639675782048)
        true false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        811950257580569325344532114104850704544712294301409752538687943980221301872935657809255365059569944722800186781631804661795287059023789953956513171002067757059511069603310629309567488765732411834654017266914889493196237953415593008455780475987307878788621602560853926720439242209333290999535519131883147837210017739292302310902594158042916847616)
        (nat_lit
        399915632825020296671989773443060831682384768876240644502839427783180132197295002442734782627650955254396539653135013413685300186049922513278905341699473525209981332073229045290346522948151628679787530117877597495126433771199982088436270048152350221806468091265814581591615032692633158469009348307383662070779581053468078442585160936176094673081856)
        false true (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641620872519062755523649362891613315843101129981283669134036593859353473711984973011874415124865957393165340663040270276)
        false (nat_lit 393215) (@Arith.Scl.Pack.ofLE cert1217 cert928 cert114 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065988647163889)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445807283896542608580914456378113487471120269145106077842197332088286048094997274674393106387)
        cert1223 cert1224 (@Arith.Scl.liftLe true (1 : ℝ) (@P) (@hp) (@Arith.Scl.Rules.one_rule)))) (@Arith.Scl.Pack.mul
        cert1217 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065993406097699)
        true (nat_lit 387346943) (@Arith.Scl.Pack.ofLT cert1217 (@Arith.Scl.RealTerm.zero) (1 : ℝ) (nat_lit 0) (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065993406097699)
        cert1228 cert1230 (@Arith.Scl.Rules.one_rule)))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        811950257580569325344532114104850704544712294301409752538687943980221301872935657809255365059569944722800186781631804661795287059023789953956513171002067757059511069603310629309567488765732411834654017266914889493196237953415593008455780475987307878788129315795911101935160726066120403111015533939703286079487766623611229176908479068922058113024)
        (nat_lit
        16519170279552598578786867555844130544936366664660842947157550943608018023131015173528144634187214044653324112582027275834051250387039997435638695699098058208404766227280896592398427098912199134005819036192116078556238565132966980152502044189194903132896511144936342405907404094769702211731273070062326818089621538161526905128701717617669024)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065998165031507)
        false (nat_lit 786431) (@Arith.Scl.Pack.ofEqRev cert1217 (@Arith.Scl.RealTerm.zero) cert928 (nat_lit 0) (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065998165031507)
        cert1228 (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 4758933809) cert928 cert930 cert1222) (@Arith.Scl.Rules.log_one_rule true)))
        (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641620872519062755523649362891612063893117042800738425511846212776466409133757790852261202692270190863141087714702208628)
        false (nat_lit 7) (@Arith.Scl.Pack.ofLE cert1217 cert927 (@v (@i)) (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677082928802189054005684429387303569)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895682584119763468001809135403285314905059)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 107777720244162381564018794129) cert927 cert932 cert1220) (@Arith.Scl.Pack.atomP (nat_lit
        4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 512907036726888092510967337291908807361) (@v (@i)) cert933 cert1215) (@hvl)))))
        (@Arith.Scl.Pack.sum cert1217 (nat_lit
        812822475966018557381716527756874608079033888812441344294113967854125409077563734084548341169309267444563149039772677920219553402813444560961113932499491021694686669411898395879982347865965138041004199764207971794187536808244075589870450141108763940621634926420555420165321039217600778926468122667965742109235409341807013609322886444882187536726364)
        (nat_lit
        25811203561800935279354480556006453976463072913532567104933673349387528161142211208637725990917521944770818925909417618490705078729749995993185462029840715950632447230126400925622542342050311146884092244050181372744122758020260906488199383617913351043741039210534211464672349123852472037528062857924396565439705877040912830413955663441054527)
        true false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        6194688854832224467045075333441548954351137499247816105184081603853006758674130690073054237820205266744996542218260228437769218895139999038364510887161771828151787335230336222149410162092074675252182138572043529458589461924862617557188266570948088674836191679351128402215276535538673177510163165390404442968893068142415653861705668898287964)
        (nat_lit
        812822469771329702549492060711799274637484934461303845046297862670043805224556975410417651096255029624357882294776135701959324965044225665821114894134980134532914841260111060649646125716554975948929524512025833222144007349654613665007832583920497369673546251584363740814192637002324243387794945157802576718830966372913945466907232583176518638438400)
        true false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641620872519062755523649362891612063893117042800738425511846224392503387721796801480989631022714138551287235222966095988)
        true (nat_lit 2) (@Arith.Scl.Pack.ofLT cert1217 cert723 cert762 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233202125988257216084640226617744564996740498275129649)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923118004270185595808544264904990796096393986290494724690966339)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 2440890637953592442809962164733171325495130968049) cert723 cert934 cert1214)
        (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 11616036981028929649095227907759516484688122428731284868641) cert762 cert935 cert1213) (@hi)))
        (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641620872519062755523649362891612063893117042800738425511846212776466409133757790339354166073159818618983582985255443876)
        false (nat_lit 393638399) (@Arith.Scl.Pack.ofEqRev cert1217 (1 : ℝ) cert147 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065993406097697)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909320815516991849346179)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 1) (1 : ℝ) cert929 cert1229) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 22647450998443248481) cert147 cert931 cert1221) cert376))) (@Arith.Scl.Pack.sum cert1217
        (nat_lit
        16519170279552598578786867555844130544936366664660842947157550943608018023131015173528144634187214044653324112582027275834051250387039997435638695699098058208404766227280896592398427098912199134005819036192116078556238565132966980152502044189242566709748107108938317828174821454331965812464592294667030308949593872117136249311077525518847408)
        (nat_lit
        9292033282248336700567613000162323431526706248871724157776122405779510138011196035109581356730307900117494813327390342656653828342709998557546766330742657742227681002845504333224115243138112012878273207858065294187884192887293926335697339428670784333992932101595893636497527669520506225063470563257366256490112004923776581102878137922207119)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641620872519062755523655320838718513388617289728521852681791495726558074036833378788618699234014642031163884690689855926)
        false (nat_lit 7) (@Arith.Scl.Pack.ofEqRev cert1217 (@Arith.Scl.RealTerm.neg cert924) cert927 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761830639392912481442058768328152639925868389338324869469954483618941616089657012488833437133264964099)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083144357629542330447557424891827)
        (@Arith.Scl.Pack.negM cert1217 cert924 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761830639392912481442058768328152639925868389338324869469954483618941616089657012488833437133264964099)
        (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        5957947106449495500246927783427169945282950091664903075588449264533053077103190665371139858866401) cert924
        cert939 cert1209)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 107777720244162381564018794129) cert927 cert932 cert1220) (@Arith.Scl.Rules.neg_rule cert924)))
        (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102633372498271109130114218884609447569999519182255443580885914075893667615168111074705081046037337626091069286021764729294730962431308778565779809556928111330977367198631212165842556506835408354490187752455418830037334974592193700959379307402373)
        false (nat_lit 2) (@Arith.Scl.Pack.ofEqRev cert1217 cert746 cert723 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641620872519034402047732246665524945420640109811796629800583729020121283179982922295560511488432518162361567890770336626)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233207007769533123269525846542074031339391488537065747)
        (@Arith.Scl.Pack.addM cert1217 cert136 (@v (@i)) (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259503024285907565219718913474081588411427417044660622631888078613104027638790465178740701375160839189273046289)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878894656770046309691816787200728701497290337)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        28353475917116226087118472476932988941795711262483756345125953774867530886617857839207923007226804133051409)
        cert136 cert940 cert1208) cert1216) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 2440890637953592442809962164733171325495130968049) cert723 cert934 cert1214) cert752)))))
        (@Arith.Scl.Pack.sum cert1217 (nat_lit
        43642332539644456069493068178211058810827240169838273446770582173018500664673286698200981223893247122883900635454240681058126389941843752143876412097261279740587212990599534165519037302624240954466151015339824200669562215622542667929828188964734435430059150611782324503809137242247067016315909125675878103562999855715622846000640530669764281609126)
        (nat_lit
        409050122780312540239911496087343069640904416996231456620793719786774658721723015941474694775469933649382092666953748317534895004979962397624314824333441254221027746260100240588788637017050502454416339843718765880416908303767693155267626821155806015201680186868161222712767053670102214456488086053951597407213002516569100181023078143438001602844416)
        false false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        41003494202507605762123338807370294021056925213358691751019846355082779597590009393498086008562520028706676177468948353680890434249920287814802953500115308893277137166754522010469380329358290059634447605546699305176001936612267358724748698623286880197025952545383514435762038468893192222467914562956870176342122125297975911068821567608545358293926)
        (nat_lit
        2638838337136850307369729370840764789770314956479581695750735817935721067083277304702895215330727094177224457985292327377235955691923464329073458597145970847310075823845012155049656973265950894831703409793124895493560279010275309205079490341447555233033198066398810068047098773353874793847994562719007927220877730417646934931818963061218923315200)
        false false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        6194688854832224467045075333441548954351137499247816105184081603853006758674130690073054237820205266744996542218260228437769218895139999038364510887161771828151787335230336222149410162092074675252182138572043529458589461924457820611754371500622661040659454558243524171720568471386188959940519512786391324376288129190719956081711912706419622)
        (nat_lit
        41003488007818750929898871762294960579507970862221192503203741171001175744583250719367395935508282208501409432472406135420661996480701392674803915135604421731505309014967186780133158179948127967559772353364560733132472478022805434266928086868915379574364911885928956192237866748324720836278954622437357389950797749009846720348865485896632651874304)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641485940203918123833540887013553151519414508057240189490462062986646839837595463774792096043063573318693903970902139874)
        false (nat_lit 2) (@Arith.Scl.Pack.ofEq cert1217 cert762 cert833 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923094772196223537949246074449175277063424610045637262121229057)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320675503944386746071716205567747119572855986656870976734538968214450616299646217700342920766000148708648266708780910817)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 11616036981028929649095227907759516484688122428731284868641) cert762 cert935 cert1213)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        134932315144631690108475878058912373702534743498236021384138173782588267232677469334162270579760589519799284625186881)
        cert785 cert941 cert1207) cert837)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        104277262389675778528592101446266074064910814570671571103932040331525613771014533282896413003306788656874108460674047178702448518068189983812469266600556492440555086809710659739515071054962483641458568200084840731639792068539442530992960832898242644181225870478131500733026801422944948415829860998630161005530796684290178223543460810080547719)
        false (nat_lit 393215) (@Arith.Scl.Pack.ofEqRev cert1217 (@Arith.Scl.RealTerm.scale (nat_lit 100) cert80) cert925
        (nat_lit
        103244814247203741117417922224025815905852291654130268419734693397550112644568844834550903963670087779083275703637670473962820314918999983972741848119362863802529788920505603702490169361280471195583204510322833476730027158218632094733429455136417962735419838531572716259029264709691246673188695788714916225169901198718871522288265895266665700)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558784473997536713253701742641165209915244780360895485571306701255194914813882019)
        (@Arith.Scl.Pack.scaleM cert1217 cert80 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693612804711955832045103228334767300271582186320947334294551364179627354198385315727162590292647096912466731886957887149162251699011987188715222882658952666657)
        (nat_lit 100) cert1276) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 263073628323957330595354407960643036349610683812448991397403087128921407784321) cert925 cert937
        cert1211) ((cert637).2).1))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        405975128790284662672266057052425352272356147150704876269343971990112486932704245727442961416909746189523940756216157540882771694053028174066807163154370050517311251141352106356606777590818689177156439803405178919453184638265997702013024906572886152015945578057040804966157531654493746015085545543250478751048703286893587641209683670912305594368)
        (nat_lit
        2232863208346565644697463313788339437497958809328876819481391845945608580150573058975452253913817347987700517229076169836353183997870436155006651433991600796792764572703660048693050195675132205654546969989719716574107094372009311503066465434874669081017252488341769263080941241699381047832909017175757448469829027130753347290609279390306617720832)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951011591251140572751073005253650645902119653097616361190199644439966980865818314428478851575303707128607951387311842740838718104945660602841212864784002607413055408233708826225651479858479540904017338078644600075553862233556546760779065341954796871372953224900358498488933846)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 (@Arith.Scl.RealTerm.neg cert914) cert915 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975510464805452124405563965616949768111286896061239652624771293396725328685315823837492598752427705852216750185914525994521822789931333059464906156979789371096537164341920320810458964808091115162307733412896093723143463776862257806287474198511130465034579396463361029677470819)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376708565428351043241652180502490590986252822876001276391201201397316746316895315014327543376306707804213236316518243891788505415192515050388425741709604665748506352410398456694288954491591143443666406338373828436997468811463027)
        (@Arith.Scl.Pack.negM cert1217 cert914 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975510464805452124405563965616949768111286896061239652624771293396725328685315823837492598752427705852216750185914525994521822789931333059464906156979789371096537164341920320810458964808091115162307733412896093723143463776862257806287474198511130465034579396463361029677470819)
        (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        9338359763676060054925980248890320454139024862947885143090247535328845588405356298970114402407963011694148889624300839810344055969369702898902070024460775726728082388943048634283362285083215749212012526880967220357388629053239408579028834047428454670098295295036271373121)
        cert914 cert957 cert1191)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        3825800147894051652340775072109792624184850703387186145164372415052634882869138963853614299452894448325995707807632257127653367833604582393795151083265379293596487292068461084387612695973766583369758464530268931475405365329)
        cert915 cert952 cert1196) (cert822).1)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        11356929567192411522915971444642839749643752081954329526170816273730512390902572931800599436003709655699160345606873422426112792957918478164706682505246992984989240380369364668238577248510397367627700653023883649567195100769090329503715339329399968877244326214303432531132717090349228148564193812946357464954778173475918311007737627107272429)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 cert379 cert123 (nat_lit
        10324481424720374111741792222402581590585229165413026841973469339755011264456884483455090396367008777908327570363767047396282031491899998397274184811936286380252978892050560370249016936128047119558320451032283347673002715821863209473342945513641796273541983853157271625902926470969124667318869578871491622516990119871887152228826589526666570)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832775243106375029830761466018479767432497693310706604736261488318804297989560312382350248069380201991600301894192384947227120030372393815758172603702342361146160905229790619380103481245324234074865842437788053604031158778911037580605859)
        (@Arith.Scl.Pack.scaleM cert1217 cert80 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693612804711955832045103228334767300271582186320947334294551364179627354198385315727162590292647096912466731886957887149162251699011987188715222882658952666657)
        (nat_lit 10) cert1276) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        18206729670290202558316828479927705079212117077966710963599113748260964658618700337802194016512229593046984427474626416683770841016053933491157896310414587639504860577863456997093012119667195970672760705017024121860610845044174508161)
        cert123 cert953 cert1195) ((cert385).2).1)))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        406817210014455135937418296412952062671014823377802627399418284044396575943990067913171114349949256627494778226056338293937279828812317880962251146866966346079892000560215585494730523936496610156166840144136120890206312347954548250824769774177017737880116050564285431137435378718142044174161236911591950068128436389791551789841824973003466876776960)
        (nat_lit
        2232912765857404302493199674391006969889593618428829221375435742378082777732948028303580425520677021887314440897410023597615176167644516662063677466474908141135745699884655094058113080553892298249499699582644990210595955813144904442857046978788277321564136303875791575331674951960170282326849142359647339084566126777548391181253170434534726067456)
        false false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        406411234885664851274746030355899637318742467230651922523148931335021902612278487705208874432469096363450677006922144767602867665019355655361348453422100749055731025297737017105531103931133897742623352468341620742799999300693251054231859802053869350519736650844073839069321979017689076686372754885530247382456872612691928097062104228354960129520128)
        (nat_lit
        405975128790284662672266057052425352272356147150704876269352709374673331711580207962239917480160264044101219134193526334412163792962225600902693444865597024160975262478568389199420005362712413543487675794500147406313047261297196592909972123148387360379399720211592068113399700452967487788482026061702685671563777099623692779720744648506747256832)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        877580921101231799498052338904219435199744479060107281567744893879175957478835181093682789249216366871049865703863807627666501833323304604065930014472128828634023945588327928727739565909890430103439729452437510241328080303113881664230625954545565036190006242321538658852702587361994447654031826297182160772649065032243142138832971056943926482)
        false (nat_lit 463103) (@Arith.Scl.Pack.ofLE cert1217 cert319 cert320 (nat_lit
        613274196628390222237462458010713346480762612425533794413224078781447669108738938317232369544200321407754657679607762615339152670618859904798086577829015410987026946187803285992791606047115392849966031718632309416400356730561399138161638390523860778808782976255761711819312377018325194610523512726063730788187323728466109659245307007932434898)
        (nat_lit
        264306724472841577260589880893506088718981866634573487154520815097728288370096242776450419705016045463295208024256045012327349162704444699267843436643113417646996999400524642734947959862775037253473697733805200824927723572552482526068987564021704257381223266065776947033390210343669253043508313571118429984461741303777032479587664049011491584)
        (@Arith.Scl.Pack.scaleM cert1217 cert147 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909275520614994962849217)
        (nat_lit 594) cert1297) (@Arith.Scl.Pack.scaleP cert1217 cert120 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509451972718927590996906344750175829403707666814237106515013424387161787683582028908299385683390468213964989271381631772676565722373920205283134867456982671959782255395403383069441199349180509154958019701204349887181367126803676967879033123389312691451139)
        (nat_lit 256) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        412336018049800164149308373471089775504517624237266787594943193533149658284139703243348658488774531952543396017942010669310812609009884472698607925604910135100809589371436510919798979967753231851631467999783008286197449720640387969734955323319285353441)
        cert120 cert955 cert1193)) cert357)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394738308587002216143698160615233955282390665914414566722582633129944680750336840824903836287768539551600012524813681992591451036390749173703448871838888282299362423000575747644602315893292172039690143433693400411546832786320838866111663950916049630084044276426308658751021040082330054)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 cert391 cert118 (nat_lit
        1032448142472037411174179222240258159058522916541302684197391374611501089698007749989907950017442924230239331318389205721362258514393602588215278470503845724212470636723368931599462233157887267622909560132026746752365203137040914821452600131089359457613398258081626756592792285732860008915662471845629327259521191298742111909784837786845587)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445690410625326005264947741684175235404193427408582422235943238236688557817264693827387541888090313060991988803232861906080539311706861535546997219863534832823149715762202812582076745175611773654954040500587978857196001479070420302824523085127566546841236202295484467)
        (@Arith.Scl.Pack.negM cert1217 cert113 (nat_lit
        1032448142472037411174179222240258159058522916541302684197391374611501089698007749989907950017442924230239331318389205721362258514393602588215278470503845724212470636723368931599462233157887267622909560132026746752365203137040914821452600131089359457613398258081626756592792285732860008915662471845629327259521191298742111909784837786845587)
        (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        44440635999963252319301644398910380742046439406574282012500981734055365203602748487859989310217086187172747518312894574560539475874821747545870370019491842600292816230478561921222369264678011807366311523105356223579529809753620682457904966734157582438154718832813741718844380747889)
        cert113 cert958 cert1190)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1962279816965628246863893342478367816722668954219086753238396961139336071065189362243998885257023967087109550849460205175621944854280637232309542724396563618338000378131136270713229053252254584827744664872468962796912191525133147440048547657248673170208889386769)
        cert118 cert956 cert1192) (cert397).1))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        811950257580569325344532114104850704544712294301409752538687943980219465876699240986440086172445170894676339416231550203993074371636364020283067970710839840807082444811507466084676234267039362161851824207586959949121931848591742643534787568608073720062517953340359895079989487131161381203027792052008977462153076731372275606326923895762608586752)
        (nat_lit
        1420962508276834977148667560286156265344881324127419468836747798397863311856248787317140339348231850992638101481178473393622101796008152641780609495764068300328663255073147627973436846286852936087647875375058030261474023964553161799322259410180203601501618350535431680251685464829008901123821350307638361622413050046176115574926246538772117480704)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        4129792569888149644696716888961032636234091666165210736789387735901995167422990117321981232566554620842876889120643871073369722349224670513321268568475544437698783593808529999209982474095862641204080323321466877996429096723387362892327817630045947876294545254213256302286730382950649928807717855082239672150436791643128843212518940713310794)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEq cert1217 cert914 (@Arith.Scl.RealTerm.scale (nat_lit 3) cert80)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975491788085924772285454113656451987470378618011513756854485112901654670994139013124894658523622889926193361888135277392842202101819394320059108352839740449545083708177142434713190398083520948730809309387842331788702748999604151327470316140843035608125239199872770957134724577)
        (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102633372498271109130114218884609447569999519182255443580885914075893667615168111074705081253660539384686003262358525156688647178303654715185382916855549792773596523403946914444398594247900929203566527611923531307401183517889643339747983578586217)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        9338359763676060054925980248890320454139024862947885143090247535328845588405356298970114402407963011694148889624300839810344055969369702898902070024460775726728082388943048634283362285083215749212012526880967220357388629053239408579028834047428454670098295295036271373121)
        cert914 cert957 cert1191) (@Arith.Scl.Pack.scaleP cert1217 cert80 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693751220179794895334420786175052229549059434551571728460972285183264257865507801315638148132864749300309734522175870641177102467061172629881113249327859528739)
        (nat_lit 3) cert1311) ((cert826).2).1)) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        1420912950765996319352931199683488732953246515027425486307906325745032487802179394271619754914329289350504141508840727311794599642256991521781545439285044283157138337392989982532296774868616285918826056234036245023952041996355070963653289889427646899066953917195557412899268218256031285800108835327549818761810877601865331353507167514615663362048)
        (nat_lit
        49557510838657795736360602667532391634809099993982528841472652830824054069393045520584433902561642133959972337746081827502153751161119999064056479024017171524917680157645441140071418236650168821819141021785237521981968198090835668969520752556702434664433339874267352417246572977615323712514980088542860602172444310784221419079024156454118656)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        7227136997304261878219254555681807113409660415788907299336274850184287962861019868324888890148566128288290107772017045653252154755945798348905158687769797175888765143803863436545292027123089019362518596567974065266683156312841140562201384935646804296198292628965034041846050100992997669474837419268543593148859037281622982551611162895790931)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEq cert1217 cert111 cert405 (nat_lit
        1032448142472037411174179222240258159058522916541091194152193246331281204186889178251834652328360861543293565553756817215482935860805799310540647800608025347736977808573527214395881864615767940593146590043257014953305861956233831131830619101935704710651099582157140212957252912497195811067704364044696530534056670245843695872115195738618497)
        (nat_lit
        6194688854832224467045075333441548954351137499247816105184081603853006758674130690073054237820205266744996542218260228437769218895139999038364510887161771828151787335230336222149410162507321078769372006524717050313377294356607309430370765833711099585547193046807893828888797188495801858407133055223847062614802367035779286679495967157172434)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        211490045153687644219922258799270093674387308340016247539191482619887524145267288384200529186770680585603290288320080631528822629019829066244505282217099718750239956459048364576605127700758659888976735154932364401381187411959843425910577165500202834198639143026366334065602295950797667479201)
        cert111 cert959 cert1189) (@Arith.Scl.Pack.scaleP cert1217 cert80 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693751220179794895334420786175052229549059434551571728460972285183264257865507801315638148132864749300309734522175870641177102467061172629881113249327859528739)
        (nat_lit 6) cert1311) ((cert410).2).1)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        6194688854832224467045075333441548954351137499247816105184081603853006758674130690073054237820205266744996542218260228437769218895139999883007059878002146440614710019705680142508927279581271102727392627723154690247746024761354458621190094069587804333054167484283419052155821622201915464064372511067857575271555538848027677384878019556764832)
        false (nat_lit 7) (@Arith.Scl.Pack.ofEq cert1217 cert924 cert1321 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761818723498699582451058274472585785585977823438141539663803306720412549983502806107502694853547231297)
        (nat_lit
        5162240712360187055870896111201290795292614582706513420986734669877505632228442241727545198183504388954163785181883523698141015745950000043279641396808517802589412130500624105484025585899258656852028937961147435337981114440544022361658716307769080834354585033225144579570036036224092025922832847264550854859005555345221569882183166009533535)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        5957947106449495500246927783427169945282950091664903075588449264533053077103190665371139858866401) cert924
        cert939 cert1209) (@Arith.Scl.Pack.scaleP cert1217 cert124 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149190000008655928279361703560517882426100124821096805117179851731370405787592229487067596222888108804472331743261553816166870917006645028915914007207244818405184566569452910170971801111069044313976436633201906707)
        (nat_lit 5) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        168928509798168074922492584536895068784071903423497839285495042097830222232157831312567298368212800365499729134721064885060086507515544794451321712016951362002574015001294718074489135015808370639795809009)
        cert124 cert950 cert1198)) (@Arith.Scl.Monomial.Proof.dist cert44 cert923 (@Arith.Scl.RealTerm.scale (nat_lit 5)
        (@S)) cert924 cert1321 (@Arith.Scl.Monomial.Proof.join (@_root_.HMul.hMul ℝ ℝ ℝ cert15 cert44 cert923) cert924
        cert1330 (@Arith.Scl.Monomial.Proof.merge cert44 cert923 cert1332 cert1329 cert1330 cert1334 cert1335
        (@Arith.Scl.Monomial.Proof.takeL cert44 (1 : ℝ) cert1329 cert1329 (@Arith.Scl.Monomial.Proof.left cert1329)))
        (@Arith.Scl.Monomial.Proof.merge cert923 cert44 cert1329 cert1332 cert1330 cert1335 cert1334
        (@Arith.Scl.Monomial.Proof.takeR cert44 cert1329 (1 : ℝ) cert1329 (@Arith.Scl.Monomial.Proof.right cert1329))))
        (@Arith.Scl.Monomial.Proof.scale cert44 (nat_lit 5) (@S) cert124 (@Arith.Scl.Monomial.Proof.rfl' cert124))
        (@Arith.Scl.Rules.Scale.linear cert923 (@S) false (nat_lit 5) (nat_lit 0) (@Arith.Scl.Rules.Scale.left (5 : ℝ)
        (@S) false (nat_lit 5) (nat_lit 1) (@Arith.Scl.Rules.Scale.nat (nat_lit 5)))))))))))) (@Arith.Scl.Pack.sum
        cert1217 (nat_lit
        778660297019765983005406297426551825658379090235051952684601738277032228496145295839075846207785995471963694700741271663985319058750700844721285343511527053851354965191307717817500581905288481296232362194578626601605737369655487976646822161802292668327757266254846871248775191365004384664844976099429474276748664774888291594148859228071337391554560)
        (nat_lit
        10961334672026540724375650585490817952902570324206572487723181266650383537991735682392602400347974862124712885894172270321854433806786547419308317457390033686969323565911158733328120687874342087444392302169877590949903657970057975425769204048695153439615852749595638959615813695249380151167265743446357354223694800747068815717458707112320764087234)
        false true (@Arith.Scl.Pack.sum cert1217 (nat_lit
        693608507538201346175566558474068714357360251184215592442780646265226474172797288198020881804541444731635362124111060502388599535204654091118206933455212809928879555903113650205565678422941022498955993171289436696821019743194276542289040496889062343645033874450229987079453105942584110190583860385087923608130217048963306863595204026638022117097472)
        (nat_lit
        85051789481564636829839738952483111301018839050836360241821092011805754323348007641054964403244550740328332576630211161596719523546046753603078410056314243922475409288194067611934903482347458797276369023289189904784717626461211434357781664913230324682723391804616884169322085422420274474261115714341550668618447725924984730553655201433315274457088)
        false false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        285603503099678533151208049880021739465581391236120735171166894046923372995521143877309651671894116418700156057699034004950263496980348858855243718623080564289909589708904365197748342095566034365400622780066298468862579997167478740207989055522484841051150180859994940686933288137843475873286335767751842517433539404859441456889512605378665882648576)
        (nat_lit
        408005004438522813024358508594046974891778859948094857271613752218303101177276144320711230132647328312935206066412026497438336038224305232262963214832132245638969966194209285007817336327374988133555370391223138227958439746026797802081051441366577502593883693590235046392519817804740634317297524617336081090696677644103865406705691421259356234448896)
        false false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        81601000886847217197125477467348215033581842752301481483945699193023301629723748568515262664627472273894150366127560662191273849990525720554418990685886200007305098249986429503936802570397178168810580698568095069611224905686410798712449500461589503253558305334276807141444721268648709777686066170456792226492548763980088271119923779061295963963392)
        (nat_lit
        204002502212831315954082572412673524431999548483819253687221194853900071365797395308794389007266644144806005691571473342758989646989823138300824727937194364282604491458917935693811539525168856196590042081498203399251355091481067941495539555060895337797591875525718133545488566869194766095600269597295050290940990640879353185769588826317369918685184)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444475726607683775609266024448374422726683945325398453000918342822241015389004839246914423869174211387570775621216286401212471127233484501580891178808106298812193032087103002765170123480032577006166028854312231199867706286258060039193433993948851241464912799431029009872372168095944344155584688664807875999313058324)
        false (nat_lit 39518207) (@Arith.Scl.Pack.ofEqRev cert1217 cert89 cert106 (nat_lit
        1032448142472037411174179222235468448624246225598572943445972041239692704759454913773813971616290939814841871243614948108549859541803007109190215314462770805928215106318916042006645241662997598898154167252460571936662331732560515231204638534538358330195966267804131638652116476706090739131779780253733964941656935814631091819524896463754017)
        (nat_lit
        1032448142472037411174179222240258159059529383667451504928450685444252620638998087144528850624724449189997375670808921065661528028972614107096185898008356427556286474572262766099653570530034488204848597917662908095914674433468339081026561333167927927864072925629862310199124988206708691897230092118434131002687219770057572988351102849304307)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        4789710434276690942729740751374892735808421686233534571695068020409937975990885792761756631078343607386992730537203166730857832097082782886139995018256452019014846977209522509546682973102578588249921028326739227286323115610065678754389761717096279217015649101424786625161204735426100765278206348541096942343681)
        cert89 cert961 cert1187) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1006467126148820731103751468751494193309638799019810988023571399164618634432216326033324879782614267368767416814727789530988585367206729074751876848022042329484908155655653186149764112657902821495183571343246482058040979071340909829912232283602303664025525239538961325604183190148274820285109443206609)
        cert106 cert960 cert1188) cert420)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        5162240712251712323445500676869597033144811335671375930994168431268443937685570036697878330091957715916825117464118649883086541955288639057237229176413929606388136108269836924129037924117633476613869790894825074032996513695182431893053945033663857880336878522571624035823905954166615199140615627036910436094192090918681160486062243164400823)
        false (nat_lit 39518207) (@Arith.Scl.Pack.ofEqRev cert1217 cert426 cert89 (nat_lit
        4129792569779674912271321454624549163652011728187343506045446604557134389553648053780674222434846900150001474634980188512379995198711646486972607528489443136265755436178640892085879778416606183761296578623271136150129024786122074605195828044552853318920780897258712873737596919026493161805986273532854061681682953573493655969455152815959444)
        (nat_lit
        1032448142472037411174179222245047869492799607484032424948721826711309548131921982917204107657110815766823642829138461370706546756576992570264621647924486470122380672091196032043158145701027292852573212271553937882867488909060357287858116989111004561416097625312911162086309035140122037334629353504056374412509137345187504516607090348441379)
        (@Arith.Scl.Pack.addM cert1217 cert425 cert83 (nat_lit
        3097344427416112233454155921957776226211566811589338931769479193197866706708635364113876451289494463347403197767524105656145663890997830871810225421363128036829919008216751505837676882587625790183806364692514268123188612992578810756215878090949172679413700507078734071685758805996766503276341698764914996172479421290875902309600378593060307)
        (nat_lit
        1032448142363562678817165532666772937440444916598004574275967411359267682845012689666797771145352436802598276867456082856234331307713815615162382107126315099435836427961889386248202895828980393577490213930756868026940411793543263848979949953603680639507080390179978802051838113029726658529644574767939065509203532282617753659854774222899137)
        (@Arith.Scl.Pack.scaleM cert1217 cert86 (nat_lit
        1032448142472037411151385307319258742070522270529779643923159731065955568902878454704625483763164821115801065922508035218715221296999276957270075140454376012276639669405583835279225627529208596727935454897504756041062870997526270252071959363649724226471233502359578023895252935332255501092113899588304998724159807096958634103200126197686769)
        (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        22793914920999416988000646011523040274187202909545557542809993640883555873536056675031691113868669520912981852190722882457343340739252625748658219799472201745676066152803849147428234864502498868702039323284166007459418398174957219334798444198943376473959820590850887141090667290590170952923229482950664064865867208410929)
        cert86 cert962 cert1186)) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        108474732357013689573485221618077999943298109921379522616233443600675758678711268491348440988234480168920621883393871841476184224565036374067313538589461461243166650776698797853032052297873475831250386882824498527267172410551427808221000806298951556378542598317374642893379729703559992110956104167879504297291544508211219183198561)
        cert83 cert963 cert1185)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        4789710434276690942729740751374892735808421686233534571695068020409937975990885792761756631078343607386992730537203166730857832097082782886139995018256452019014846977209522509546682973102578588249921028326739227286323115610065678754389761717096279217015649101424786625161204735426100765278206348541096942343681)
        cert89 cert961 cert1187) cert434))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        244803002660541651594078756415559563005462385831528254097457535856589602100048303529027833559830397083475328642750830405963377748500967398735815256857369405840087481238233937013245367511413109049574261157319623882638061382959970038217350356964487664808943548380257910428611711230191086303049622493365557208385096809235713300638352129355962108870656)
        (nat_lit
        163202001777981161430279752178487411886316474116566603174156216361713499077227840791683396572816931229459877423661196091474958289723337833527147957974762839798882484955975347994571968815961879083981109233903514345320378363066827763863701084402089837784940145209977135963908106574549548014247902123970523882311580834868152106067339291903394125578240)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822371152359401515735105046479094128408668881070860547810434186890331901635146937812256697205186622079000169388150570722561912180303126509901799253998209584275795479453516828740898155614388517008688231859964905038526522173921824320110946862337315986177212385332437063663607499801048380510307089302642769237753546855577357844)
        false (nat_lit 118554623) (@Arith.Scl.Pack.ofEqRev cert1217 cert147 cert86 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909275520614994962849217)
        (nat_lit
        1032448142472037411196973137161257576046523562552825724471534136885046683988498441986392595510236934465864448150245374260541185001380722722184761821932881263773956109004528238770577759834816295022791924626509753778466949644094602266990796159999638665140830390757464776843172576513957275374295234169485340630006266062859962232931860614508627)
        cert1297 (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        22793914920999416988000646011523040274187202909545557542809993640883555873536056675031691113868669520912981852190722882457343340739252625748658219799472201745676066152803849147428234864502498868702039323284166007459418398174957219334798444198943376473959820590850887141090667290590170952923229482950664064865867208410929)
        cert86 cert962 cert1186) cert439)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        4129792569996624377053730578534517857852169666108508846710767258518237949383429552060746190030097802751073060389307027572580170885363471783111925469261228641715800598953660752900839248985224205611274408847271474084057110157090821624900124125114424160754965033079868802854322406890250388232378910601678190527049729453019532314505234951529030)
        false (nat_lit 39518207) (@Arith.Scl.Pack.ofEqRev cert1217 cert442 cert83 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036525881902048483972005823184009700949558095894697287718819470614000286465101041248505438065099238757450179707438037243254013832291467701309013212954817318555068741908649981530142804804167735008073764270295614351611826916682087188575818689638228022362232771)
        (nat_lit
        1032448142580512143531192911813743380676600916484600794118726456591734570046364207024220308128049318779067237205297326623022074990666184064292454855260942176614759350448222687801600491535044498173237165593257641792589408848077608670082805570045682252104983502937063998686587398816486117936764558989851273844962540877200842676277212589296259)
        (@Arith.Scl.Pack.scaleM cert1217 cert120 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345508627300682827990668607728003233649852698631565762572939823538000095488367013749501812688366412919150059902479345747751337944097155900436337737651605772851689580636216660510047601601389245002691254756765204783870608972227362396191939563212742674120744257)
        (nat_lit 3) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        412336018049800164149308373471089775504517624237266787594943193533149658284139703243348658488774531952543396017942010669310812609009884472698607925604910135100809589371436510919798979967753231851631467999783008286197449720640387969734955323319285353441)
        cert120 cert955 cert1193)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        108474732357013689573485221618077999943298109921379522616233443600675758678711268491348440988234480168920621883393871841476184224565036374067313538589461461243166650776698797853032052297873475831250386882824498527267172410551427808221000806298951556378542598317374642893379729703559992110956104167879504297291544508211219183198561)
        cert83 cert963 cert1185) cert447)))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        82412951144427786522470009581642346511248524094356778546070356193870035092260966753174884466800948385909180532899459886499040888960090334924939523375402767091474544202568996976474915560215658003186540863281108277659748707153760303983568097356531986168089088576221632937549528276432571653737510588982212423942871157629829614942338070847718478315520)
        (nat_lit
        2638838337136850307369729370840764789770314956479581695750735817935719231087040887880079936443602354419152043730751275097678634585956418678138886680911476831000865085625070635459987922131800794089828160008081627124968919307451130374213567556698338514634303228395251231772557145987702820523605125359338244675576568295155115611317130585596796141568)
        false false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        81601000886847217197125477467537495806703811800055368793531668249889813790388031095365629101741378441186380346117828081837245601901066544970983010204400699334415033132965686347035840406020553556262046398176564307285400043281122083529561673770485074590926861408597650020664759628493556925407679883413318757825209072426792739799119805082445826228224)
        (nat_lit
        811950257580569325344532114104850704544712294301409752538687943980221301872935657809255365059569944722800186781631804661795287059023789953956513171002067757059511069603310629439075154195104446924494465104543970374348663872638220454006423586046911577162227167623982916884768647939014728329830705568893666117662085203036875143218265765272652087296)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318116039365956456547663590116482250758698067257891998268285378184182500895438321193153223081418597385412086069545572529486519607193042905344975051510585210583340774116027137776775844695267587085009764655162766618228005856475288496128687433388388804394303701217509997385453945914562390904461030211822419828)
        false (nat_lit 39518207) (@Arith.Scl.Pack.ofLE cert1217 cert106 cert80 (nat_lit
        1032448142472037411174179222240258159057516449415153863466243182506749632252378809546489228648677306391668138401944488413594878269407385572358651064378900848494309303837849307950149816833990403545878781606351601723615146208152533438036194190481434963747990967487180490539300523639504084569179041639356208351478853389761023347780883962891089)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693751220179794895334420786175052229549059434551571728460972285183264257865507801315638148132864749300309734522175870641177102467061172629881113249327859528739)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1006467126148820731103751468751494193309638799019810988023571399164618634432216326033324879782614267368767416814727789530988585367206729074751876848022042329484908155655653186149764112657902821495183571343246482058040979071340909829912232283602303664025525239538961325604183190148274820285109443206609)
        cert106 cert960 cert1188) cert1311 cert493)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074379158412157960120962764651246500575699739237143550161880509500086585773664251269448913530774141359069669125183944271610435215418796951510627840360369919499118226756)
        false (nat_lit 393215) (@Arith.Scl.Pack.ofLE cert1217 cert928 cert148 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369212755923106388233204566878895169677083036579909298168065988647163889)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037354256718475947675087400961484493320789974326822739725620978122324761092218445237502355009373772146313746018795711067043556320249119868474047931062201853510471062867)
        cert1223 (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        329355024793935229212037271722486065880209416501929289361446744562936410772639205555796487973402933557822912407477862476677425079442785437468021764033787517064965169)
        cert148 cert946 cert1202) (@Arith.Scl.liftLe true (1 : ℝ) cert44 ((cert700).2 cert543)
        (@Arith.Scl.Rules.one_rule))))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        811950257580569325344532114104850704544712294301409752538687943980221301872935657809255365059569978792851627051668421625055383288707905063362972259892738842496074310312177537669954506829024899617678832879350021617486589418669785290652495655350306802218561041715193430574704616582096261444099651067511051825868841557730649157308246011174089916416)
        (nat_lit
        1826888079556280982025197256735914085225602662178171943212047873955497929214105230070824571384032375626300416679082853472623251297248513614775914421018737988504790775312893097790033415302775894472149327128731605507482329888781345083561071901348031712415742186680057801197852529405606559079505474291827192849707726737424466454008884574422706225152)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401842226286893340221205711505593080413576923021881764457038478841334814229780928726080593945884449304399701129531915327673821560337792182038614032364671839951988326302066626420859315445191094574228035144834014449739689020107648613759984362727076)
        false (nat_lit 393215) (@Arith.Scl.Pack.ofLE cert1217 cert926 cert122 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369157475971990775368290405092544372580642561443262477663528607627314129)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700964435454136303844500971877389931223577083294463283263409840816036925024724891701178900263872003429036011367524660417908911239527355922507236270539990394145956379743545226051701839473200319205937630052289641869097127576845170950231376735412947)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 55279951115612864914161786350797096440475136646820504537385778783569) cert926 cert936 cert1212)
        (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        86644621379267467796232249186782033577243567044802069781202790739035819668854676277206581859557553672321605517405508144000918716919662975858508715308948339924433185023825682489083550093930972733063173394472192014090996935872782165383329315249)
        cert122 cert954 cert1194) (@Arith.Scl.liftLe true cert633 (@S) (@hs) cert640))) (@Arith.Scl.Pack.sum cert1217
        (nat_lit
        1217925386370853988016798171157276056817068441452114628808031915970331952809403486713883047589354917084200280172447706992692930588535684930934769756503101635589266604404965943964351233148598617751981025900372334239794356930123389512683670713980961818181701686928820383357649276711518210727412750546175533877937340748466165550572279012635568898048)
        (nat_lit
        608962693185426994008399085578638028408534220726057314404015957985165976404701743356941523794677458542100136506635146479930320708712828683841144664515636352915524170907927153825682182154177276720168301228359271267687972958657955570877401187367069894234040499751237417840203252694088348352092723745651658971770385988958300903436605561787137327104)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102633372498271109130114218884609447569999519182255443580885914075893667615168111074705081046037337626091069286021764729294730962431308778594133285474044337416843889691213946934125968199458340269502641159504022923628084178838515092397763602283653)
        false (nat_lit 393215) (@Arith.Scl.Pack.ofEqRev cert1217 (@Arith.Scl.RealTerm.add cert925 cert114) cert926
        (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891750727379524014509819529820641620872519062755523649362891610811943132692546564857932325236339171383912494258056150104572462282396419794384417402386)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558521400369268035874222001098118728665245966773523511716556118672603379184881267)
        (@Arith.Scl.Pack.addM cert1217 cert925 cert114 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445806031946558258326740888798592511033825243923842545558993270587588511895080937071998313377)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445804779996574434219823969133732725305346139988651712497156833984873770501338857312419089009)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 263073628323957330595354407960643036349610683812448991397403087128921407784321) cert925 cert937
        cert1211) cert1402) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit 55279951115612864914161786350797096440475136646820504537385778783569) cert926 cert936 cert1212)
        ((((((((cert813).2).2).2).2).2).2).1 cert640))) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102633372498252902400443928682051130741519591477176231463807947364930068501419849780691437551764306234579982647497921079955917148121925714505010922073719758270469664262071827393611921661826316081200784025327855284476653996573389197980781869441413)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 cert496 cert84 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665495866023739189053847981551519751749757750270179309339632179296363812755789743869751860344673595571935396954892929513274899386774994906779460961076547922732915322474914090566303275976426989884394587150675618667674971691499425572722066)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445889906387075562524125062987634847026327730016015294258797193921741529156504918697831095523040104773794140933268133801035328898417506481356296719347)
        (@Arith.Scl.Pack.addM cert1217 cert123 cert148 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832738829647034449425644832361519912022339269076550671314334290091307776060243074981674643681347177532414207925337435694393752488690361707891190287909721531970881895508634892466109295221084899682924496916378019555787437557220949231589537)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056036695546668888077216663326418039521189029555493818881146898084633198888270673166826390762033426966279198100193980755342090201470090234297599111887534134278476341132529)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        18206729670290202558316828479927705079212117077966710963599113748260964658618700337802194016512229593046984427474626416683770841016053933491157896310414587639504860577863456997093012119667195970672760705017024121860610845044174508161)
        cert123 cert953 cert1195) cert1416) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        14542697313555269215298077314036590068198638253469577351387889794970635104549485075172416651871569227262038098456717998748989119338415362890621649)
        cert84 cert944 cert1204) cert545)))))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        5074692207222985699515559235692983624178929014952602157909641080752977172909573212010066221117212246268171877486046905319665146557300825750695377941187658660384496133670391875538829734645942417349127206347950563869641546396065802199166064558849652948769530202694833889846191646920424917873212904506755513197462618934227466593211584266214493051945)
        (nat_lit
        5886642464803555024860091349797834328723641309253970329813540185897406365082162470382536179230762615856541008408125365002189287249485721668612939516202375026584827432240766857789290953228399670095265095821927027080262111573992173226603139489845500490846322546900805069769622048328955233294052838939601841026232181812841349124247122846106271035289)
        true true (@Arith.Scl.Pack.sum cert1217 (nat_lit
        1014937821975711656680665142631063380680890367876803771308148768811068737041515585898444359292243612551537571079616772880574492377572428410913292903921876294201026709760171113822881216112199312141378704555129495674034499492996971688522880901085890861251964029535377961947473592917557757717122865816256446961644080579311050270480583241212270542848)
        (nat_lit
        4059754385247274042834894093061920243498038647075798386601492311941908435868057626111621861824968633716634306406430132439090654179728397339782085037265782366183469423910220761715948518533743105207748501792821068195607046903068830510643183657763762087517566173159455927898718054002867160156090038690499066235818538354916416322731001025002222509097)
        true true (@Arith.Scl.Pack.sum cert1217 (nat_lit
        608962693185426994008399085578638028408534220726098895038804796820958086105047756993816676762458640190137477688800870549676848848060533433935036311441821948610551677071206129165106748582082711616375154009981422045066720675910930008186618428017543032491261396753696793462294879320642133177739623149993852229141077634796646541748852718049642741760)
        (nat_lit
        405975128790284662672266057052425352272356147150704876269343971990110650936467828904627682529784972361400093390815902330897643529511894976978256592480054345590475032688964984657774467530116600525003550545148073628967778817086041680336262473068347828760702632781681168485178713596915624539383242666262594732503002944514403728731730523162627801088)
        false true (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749624119542637150048934723338343545313485802595837700603180630888309737500761295821370750597299881166134856272118177041000728384039129164370636407021160762298634752512843153486510777435344373669576098343060766913842537927212841262203575857204069720576731332663112086373061099479887638614492033095)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEq cert1217 cert113 cert549 (nat_lit
        1032448142472037411174179222240258159058522916541302684197302493339501163193369146701110129255958831351426182754364203757894147783986397091239558491883411551838125141686743142450341154206137624127817819391987763067164617504579957697610155392560003433998665635035416044145633226113352767550746661912161012094644881861076484426347149025349809)
        (nat_lit
        2064896284944074822348358444480516318117045833082816858439847555595222175150176166784692466581741771829204705555373297003401673586764200208641607642972860566338915859041640896678823216430269397032944479242764749775988869006197477646763514183538339626768248207502511168695628977462504436518973914819171651017441491200022995461291465466683286)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        44440635999963252319301644398910380742046439406574282012500981734055365203602748487859989310217086187172747518312894574560539475874821747545870370019491842600292816230478561921222369264678011807366311523105356223579529809753620682457904966734157582438154718832813741718844380747889)
        cert113 cert958 cert1190) (@Arith.Scl.Pack.addP cert1217 cert114 cert111 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445807283896542608580914456378113487471120269145106077842197332088286048094997274674393106387)
        (nat_lit
        1032448142472037411174179222240258159058522916541514174242500621619721048704487718439183426945040894038371948518996592263773470437574200368914189161779231928313617969836584859653921522748256951157580789480757494866223958685387041387232136421713658180960964310959902587781172599349016965398704769713093808820109402913974900464016791073576899)
        cert1224 (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        211490045153687644219922258799270093674387308340016247539191482619887524145267288384200529186770680585603290288320080631528822629019829066244505282217099718750239956459048364576605127700758659888976735154932364401381187411959843425910577165500202834198639143026366334065602295950797667479201)
        cert111 cert959 cert1189)) cert574)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836997884390999300511844324569624113843116913434857813535311610657112777546075526357226971111361048728168888146477420968023521347954882796812055152299207897250339419062311526053892663226982234510436)
        true (nat_lit 196607) (@Arith.Scl.Pack.ofLT cert1217 cert87 cert126 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689758951381914420362292595136214782091763045907875881479681917454232508833905138068063449810494698058660113846516587219061793108016061719937)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418516690762361275213955119513587088941423231422411938171621851705730863125713233762090756329269285682261012264997739050569288839120977658743991702488713199191679305215794938834830870118966172790499)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        3055872995344548028215300044749285998778773569924552264641067167860378850785038324783394072180836509563236519992690236374957977344377761)
        cert87 cert943 cert1205) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        35497133723249916065914457550064039729549409966062807932089698475953360802912951654496797891523857579566458965792492047888469908221735637603469284146320296509628132758358925532702052972766692801)
        cert126 cert949 cert1199) cert586))) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        608962693185426994008399085578638028408534220726057314404015957985165976404701743356941523794677458542100140086223853496346465294267842465467384878251550817794633302202482971982175616574299308873131302317363501827884554979234942567411505108900231359224906978301426221162159489913630180256849716968482651691585092834549474534004866485788445966336)
        (nat_lit
        3450791692061847048826495007483282215089504426349741072197476353956742459463355882754680338030291175174534166320206278942744188885460554874314700159014231548388836121707737789733772901959443796334617199475457566367722491923833887943231678548863530728292659194858029706736558564089236979899240321722016414544233445520366941788726134539213776542761)
        false true (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102633372498271109130114218884609447569999519182255443580885914075893667615168111074705081046037337611548371975522368509341201676610018755144781030783240555953506359361909083873288421191559754724373967328301247617518579277290214711531913685040517)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 cert589 cert87 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836962387257276050595778410112074049803387364024891736184682210459240604231743327584282450864117270179785540222922148162320515643696814483415041707775328268569568377199022704690680168507942934565058)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689765063127905109458349025736304280663760603455015730584211199588568229591606708144713016598639059731679240319556572599534543023970750475459)
        (@Arith.Scl.Pack.addM cert1217 cert84 cert114 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445860820992448451985694466833006773846191332739508355104094418142151587886295819727680750689736361635339616857071220365037830920178829650630515476049)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259531377761824681445804779996574434219823969133732725305346139988651712497156833984873770501338857312419089009)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        14542697313555269215298077314036590068198638253469577351387889794970635104549485075172416651871569227262038098456717998748989119338415362890621649)
        cert84 cert944 cert1204) cert1402) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        3055872995344548028215300044749285998778773569924552264641067167860378850785038324783394072180836509563236519992690236374957977344377761)
        cert87 cert943 cert1205) cert605)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        1150263897353949016275498335827760738363168142116580357399158784652247486487785294251560112676763725058178055440068759647581396295153518291438233386338077182796278707235912596577924300653147932111539066491819188789240830641277962647743892849621176909430886398286009902245519521363078993299746773907338804848077815173455647262908711513071258847587)
        true (nat_lit 2) (@Arith.Scl.Pack.ofLT cert1217 (@Arith.Scl.RealTerm.scale (nat_lit 65536) cert916)
        (@Arith.Scl.RealTerm.add cert785 cert1441) (nat_lit
        67662521465047443778711009508737558712059357858450812711557328665018441822744638150771280421630828726900015565135983721816273921585315829496376097583505646421625922466942552442463957397144367652887834772242907457724270271813517691100944205628647804556056778947141505275828019159474481907164046194900311836121781763333515357143056546000926736384)
        (nat_lit
        1082601375888901572496787326319023179651108784258129544687601455987229044665040656100788832255132896331278039874932775925765122373568202461941857288754571536374652784768970044135460343256003564458651231719576281331516560369464444956642948643992529104874829619338868396969691502203604511392582727712438493011956033410122131905765654967070332111203)
        (@Arith.Scl.Pack.scaleM cert1217 cert916 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909122776364342005784621341028269162056824596846727623066342590624381629667772888888471989621522854335988365407671250252471937969)
        (nat_lit 65536) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        642133956468430474910036733555519388981435099830898334026622131541476720460315678406905548154228700591543890496815740934159729)
        cert916 cert942 cert1206)) (@Arith.Scl.Pack.addP cert1217 cert785 cert1441 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320945368574676009451933157323864944320261056143867448777307244562015792834111572639011245307159669887687865278031284579)
        (nat_lit
        1082600343440759100459376152139800939392949725735213003384917258640295069163914210412340486746093259630400249042175739549060382745365053271942017561336090342746014759471080839079423318354309882446205356355886519324261650604554124011274373967983077171717505754394548135913547634754827204148020711919604381439317022164814972235877967101792300826624)
        (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        134932315144631690108475878058912373702534743498236021384138173782588267232677469334162270579760589519799284625186881)
        cert785 cert941 cert1207) cert1446) ((((@Arith.Scl.Rules.log_rules true cert785)).2).1 cert831)))))
        (@Arith.Scl.Pack.sum cert1217 (nat_lit
        4059754385247274042834894093061920243498038647075798386601492311941908435868057626111621861824968633716634306406430131686907738544517666031476821519985089380798426695722793375665139005821999251018425957046774556611273951018860130673197362268871733501189942592104634200567356715026183707245205477622311992462829499551968422383940921000623872290713)
        (nat_lit
        1826888079556280982025197256735914085225602662178171943212047873955497929214104844270914317405793982139906702001695233315281548704968055637136117996217285645786400736517973482124151947406400419076839138775152470468988160555132042553405777220973766989656379954796170869202265333302771526048847361317289848563402682260872926740306201845482398744576)
        true false (@Arith.Scl.Pack.sum cert1217 (nat_lit
        3450791692061847048826495007483282215089504426349741072197476353956742459463355882754680338030291175174534166320206278942744188885460554874314700159014231548388836121399578585965523362245355766519520211772001671073170508222526101658168067679472805411773123563862038904240027316322382848398103898804687689464341920057662908557093779018867635597209)
        (nat_lit
        608962693185426994008399085578638028408534220726057314404015957985165976404701743356941523794677458542100140086223852744163549659057111157162121360970857832409590574323214789699615643576643484498905745274772885538103442796334029015029294589398928089416819028242595296327329398703800858847101578817624302998487579494305513826847141981756236693504)
        true false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        1150263897353949016275498335827760738363168142116580357399158784652247486487785294251560112676763725058178055440068759647581396295153518291438233386338077182796278707133192861988507787415118588839840070590667223691056836074175367219389355893157601803924374521287346301413342438774127616132701299601562563154780640019220969519031259672955878532403)
        true (nat_lit 2) (@Arith.Scl.Pack.ofLT cert1217 (@Arith.Scl.RealTerm.scale (nat_lit 65536) cert137)
        (@Arith.Scl.RealTerm.add cert136 cert1441) (nat_lit
        67662521465047443778711009508737558712059357858450812711557328665018441822744638150771280421630828726900015565135983721816273921585315829496376097583505646421625922364222817853047444159115024381188838871090942359540275704710922397678722365443286890409196873742379130045405493010833226394536009351437527952763054153511578165932117278366038556672)
        (nat_lit
        1082601375888901572496787326319023179651108784258129544687601455987229044665040656100788832255132896331278039874932775925765122373568202461941857288754571536374652784768970044135460343256003564458651231719576281331516560369464444821710633527714314913515177647544967171367936945763294389738165290250125035202017585865709391353099142394589839975731)
        (@Arith.Scl.Pack.scaleM cert1217 cert137 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297887637677274369010073228683843707105085313277318718571101451277502405986364218800153967425489406469408112265098465131122228920532369254112670177658907371697664885438801244598977)
        (nat_lit 65536) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1567378762655891620453328602168258604448729936191193808869532933853545013543024527478380542540089113288104114290791984159312672197624782499499424129208211633282627192161498721)
        cert137 cert947 cert1201)) (@Arith.Scl.Pack.addP cert1217 cert136 cert1441 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254909764910320810436259559731237741797671893150419035454389311008467185590144578330520653762700563700894419117221175292797539149107)
        (nat_lit
        1082600343440759100459376152139800939392949725735213003384917258640295069163914210412340486746093259630400249042175739549060382745365053271942017561336090342746014759471080839079423318354309882446205356355886519324261650604554124011274373967983077171717505754394548135913547634754827204148020711919604381439317022164814972235877967101792300826624)
        (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        28353475917116226087118472476932988941795711262483756345125953774867530886617857839207923007226804133051409)
        cert136 cert940 cert1208) cert1446) ((((@Arith.Scl.Rules.log_rules true cert136)).2).1 ((cert683).1 ((cert620).1
        cert820 (((((cert397).2).2).2).1 ((cert559).1 cert704 ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit 6)
        (@Arith.Scl.Rules.powEven (nat_lit 3)))).1))) (@hus))))) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102633372498271109130110393084460749598750595917365320693246624804639558528721057635577614220395327244597093072371854340125746644765365677028882799270264126672460063896663901404466749592086074051419976896282465609169410676602751804845896310202213)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 (@Arith.Scl.RealTerm.add cert125 cert915) cert916
        (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753405653456257600408750756189946839499617986779341669323665020610675920538382881369233403310364599429718702367486498942587468303890063291884993017507244167008631862127502965357899731610481747777857673505149563139964161969944786)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056037024901693682012445875363689762007254910407044277278866734441414495380200834787467046389419734395834887464583108693520245285800717831311737171453188664881734340257427)
        (@Arith.Scl.Pack.addM cert1217 cert125 cert915 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628202345270403257237600468098613533604747167304754147958189279491253304632833567162656797414402118042383870315313218195433215450661354866099806032018712702691688645585779552344282551867358006683704795240829643969212417)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376700913828055255138347498952346371401004453174594502018910872652486641047129576736399836147707802015316584325102628627274250108456847841223638151407438134989919159435814319772120179266199195910499666821444767899134518000732369)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        803919596582489818013095015104420550721900301889066712414190759141242530122599350457495362792278426565944218159566391465995144677080458715368350500053231417742647425014534612617809725029896204502927236349436885281)
        cert125 cert951 cert1197) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        3825800147894051652340775072109792624184850703387186145164372415052634882869138963853614299452894448325995707807632257127653367833604582393795151083265379293596487292068461084387612695973766583369758464530268931475405365329)
        cert915 cert952 cert1196)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        642133956468430474910036733555519388981435099830898334026622131541476720460315678406905548154228700591543890496815740934159729)
        cert916 cert942 cert1206) ((((((((cert806).2).2).2).2).2).2).1 ((cert802).1 cert669 cert829)))))
        (@Arith.Scl.Pack.sum cert1217 (nat_lit
        608962693185426994008399085578638028408534220726057314404015957985165976404701357557031269816439082090732141964265834804218666073217404216014419651219955291792728867082459840127922763797344727708492462722842948472266313457123854648330597834980448937168131314881747051732733573496806576260708563368889739158055363330232609046978580868644739153920)
        (nat_lit
        1217925386370853988016798171157276056817068441452114628808031915970331952809403486713883047589354900049174560037429398511062882631750651421121698344997330353993671869435513641996229183609055691368346676052309521996721847098008187905075179385993318052488248639914423817469531759805964949788138797948400109405347318930640317693327620976837659590656)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337063382756710153281855682834534413473845595317681203578783183878654071305440039529381962418021951498046482156358564899233461826186334983684622769455586012005262236709495284714600277277027115131290352241499870688174990658411100968211137712250938970168958439476749365)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 cert611 cert128 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891374934411201113645154805043701656437468890578053000429593184038926652824246410883897612743705186195406439071231315873991879435973642823674153510180179556292468559014555922807001426230878766720471108683631246376530879158392870734014711933615225474880796394593493378)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628645484349674316765302640043085127249025241582390212692160010469259275406455712793677694939361907598851046148348410819243557868624311644111500018230234196425778635713495288162044883255987)
        (@Arith.Scl.Pack.addM cert1217 cert122 cert118 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700791146211377768908908507379016367156422596160373679123847435234558853385387182348624487100152888321691368156489849401620909402093516596555519253109372497466107513373497574686723672373012457260471503705500697485068945582973425385900610076782449)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445686486065692074008454013897490278668559982070673984062436761442766279145122563448663053890319799013057814584131162985670188067817152974272532600778086039695913039761446550309535318717505269145784385011258233919270407654687370036529642988032252049494895784516710929)
        cert1502 (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1962279816965628246863893342478367816722668954219086753238396961139336071065189362243998885257023967087109550849460205175621944854280637232309542724396563618338000378131136270713229053252254584827744664872468962796912191525133147440048547657248673170208889386769)
        cert118 cert956 cert1192)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        7459051785111709265615141391445236579366218700450684905100704348954596019453262299933114680461792819099589827010450030801945517923410906933139335064519342742055804197120096051477158289)
        cert128 cert948 cert1200) cert648)) (@Arith.Scl.Pack.sum cert1217 (nat_lit
        608962693185426994008399085578638028408534220726057314404015957985165976404701743356941523794677441507074419951205545014716417337482808955654313473724800004726267318179424071542856469157183820680969243569167155364424077637100175169629000128308272944562236869408083365797438884340248851689591899813408651714135577953103005735088572844126625529856)
        (nat_lit
        608962693185426994008399085578638028408534220726057314404015957985165976404701743356941523794677458542100140086223853496346465294267842465467384871272530349267404551256089570453372714451871870687377432483142366632297769460908012735446179257685045107926011770506340451672092875465716098098546898134991457691211740977537311958239048132711034060800)
        false false (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102546727876891841662317986635423469456018858105028654606119815705705353695801145135785263861001692102911598557368750836304105820211665698389689780213790611583642931152767770372715679627730568896443175320478575206174611170974760615481429260897957)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 cert651 cert125 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401668937044134805285613247007219516346422435887792160317476073259856742590443219044171155988230104985017786196011038431176403220974663494640152451997643170632933904135531001653002870473206438015813593906970787719366544694860959520179086417914978)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203953109596422217236494288643742445848611105357926091614107872771587117893812361357712405127702599237002203749537328216147440950709027017236768719712809154524130880629581413507787486808066476113801095302342842982979)
        (@Arith.Scl.Pack.addM cert1217 cert148 cert122 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297889205056036695546668888077216663326418039521189029555493818881146898084633198888270673166826390762033426966279198100193980755342090201470090234297599111887534134278476341132529)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700791146211377768908908507379016367156422596160373679123847435234558853385387182348624487100152888321691368156489849401620909402093516596555519253109372497466107513373497574686723672373012457260471503705500697485068945582973425385900610076782449)
        cert1416 cert1502) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        803919596582489818013095015104420550721900301889066712414190759141242530122599350457495362792278426565944218159566391465995144677080458715368350500053231417742647425014534612617809725029896204502927236349436885281)
        cert125 cert951 cert1197) cert670)) (@Arith.Scl.Pack.mul cert1217 (nat_lit
        3097344427416112233522537666720774477175568749623908052592040801926503379337065345036527118910102633372498271109130114218884609447569999519182255408083752183366925818156380058051415580504719394365323041194368319866423387964416568682078955371526311787546853487682802590291813534880147797132094818801836434383197738533209797964676148135940725)
        false (nat_lit 196607) (@Arith.Scl.Pack.ofEqRev cert1217 cert674 cert137 (nat_lit
        2064896284944074822348358444480516318117045833082605368394693867951002252891376896691018079273401755581665514072753409479256406298379999679454836926890123545341627927383945258370622266369378346321700746983631128765464668774073198569002564066677102863360279001035167901818486488165057249586218054298158765206690572745088866513982962568344306)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628638025297890772434799680793314135341048043622294210737191100958719190343370113076391304849208924186574486647634688473327046715090547545876764503677669176507165788120931450693185567596419)
        (@Arith.Scl.Pack.addM cert1217 cert128 cert126 (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418481193628630566246104093346771409760302236775866509144989311322349809060561366214416806269077828710000984013212846968694389919181953977588464822297633739560105157740294524105101047969941928939409)
        (nat_lit
        1032448142472037411174179222240258159058522916541302684197346933975501126445688448345509039636700877790832757036376704739628203149189999839727418445696494914775381823290598486960861964132602479812555757672308778956404107407858781762733486237967101879347066154066473511899304534187468784763920420558598660048950278220983765466013020639404897)
        (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        7459051785111709265615141391445236579366218700450684905100704348954596019453262299933114680461792819099589827010450030801945517923410906933139335064519342742055804197120096051477158289)
        cert128 cert948 cert1200) (@Arith.Scl.Pack.atomM (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        35497133723249916065914457550064039729549409966062807932089698475953360802912951654496797891523857579566458965792492047888469908221735637603469284146320296509628132758358925532702052972766692801)
        cert126 cert949 cert1199)) (@Arith.Scl.Pack.atomP (nat_lit 4758933808) (nat_lit
        516224071236018705587089611120129079529261458270651342098673466987750563222844224172754519818350438895416378518188352369814101574594999919863709240596814319012648944602528018512450846841006222937681844881003627454882455160405218129765688880912340722903015973279260700184606377961553194116602283439447584838541518289954649084032996703048849)
        cert964 (nat_lit
        1567378762655891620453328602168258604448729936191193808869532933853545013543024527478380542540089113288104114290791984159312672197624782499499424129208211633282627192161498721)
        cert137 cert947 cert1201) cert708))))))))))))))))) cert355))))
  · refine le_trans ?_ hi.le
    exact le_add_of_nonneg_left (mul_nonneg (by exact (
        let cert26 := (@_root_.instHMul ℝ (@_root_.Real.instMul));
        let cert36 := (@_root_.instHPow ℝ ℕ (@_root_.NPow.toPow ℝ (@_root_.Monoid.toNPow ℝ (@_root_.Real.instMonoid))));
        let cert42 := (@_root_.HPow.hPow ℝ ℕ ℝ cert36 (@D) (nat_lit 6));
        let cert43 := (@_root_.HMul.hMul ℝ ℝ ℝ cert26 (@P) cert42);
        let cert44 := (@_root_.HDiv.hDiv ℝ ℝ ℝ (@_root_.instHDiv ℝ (@_root_.DivInvMonoid.toDiv ℝ
          (@_root_.Real.instDivInvMonoid))) (@S) cert43);
        let cert45 := (@_root_.LE.le ℝ (@_root_.Preorder.toLE ℝ (@_root_.Real.instPreorder)) (0 : ℝ) cert44);
        let cert56 := (@_root_.Inv.inv ℝ (@_root_.Real.instInv) cert43);
        let cert57 := (@_root_.HMul.hMul ℝ ℝ ℝ cert26 (@S) cert56);
        let cert59 := (@Arith.Scl.Pack.Slots.nil (nat_lit 4));
        let cert60 := (@Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) cert57 cert59);
        let cert71 := (@Arith.Scl.Pack.Env.mk (nat_lit 4) (nat_lit 5) cert60);
        let cert78 := (@Arith.Scl.Pack.full (nat_lit 4) (nat_lit 5) cert60);
        let cert102 := (@_root_.HPow.hPow ℝ ℕ ℝ cert36 (@D) (nat_lit 100));
        let cert127 := (@Arith.Scl.RealTerm.weaken (@Arith.Scl.RealTerm.zero) (@P) (@Arith.Scl.chainSW
          (@Arith.Scl.RealTerm.zero) (1 : ℝ) (@P) (@Arith.Scl.Rules.one_rule) (@hp)));
        (@_root_.Classical.byContradiction cert45 (@fun (xarg1 : (@_root_.Not cert45)) => (@Arith.Scl.Pack.finish (nat_lit
          4) (nat_lit 5) cert60 (nat_lit 20) (@Arith.Scl.Pack.sum cert71 (nat_lit 9) (nat_lit 11) true false
          (@Arith.Scl.Pack.ofLT cert71 cert57 (@Arith.Scl.RealTerm.zero) (nat_lit 9) (nat_lit 0) (@Arith.Scl.Pack.atomM
          (nat_lit 4) (nat_lit 5) cert60 (nat_lit 1) cert57 cert59 cert78) (@Arith.Scl.Pack.zeroP cert71)
          (@Arith.Scl.Asym.realNLe (0 : ℝ) cert44 (@xarg1))) (@Arith.Scl.Pack.ofLE cert71 (@Arith.Scl.RealTerm.zero) cert57
          (nat_lit 0) (nat_lit 11) (@Arith.Scl.Pack.zeroM cert71) (@Arith.Scl.Pack.atomP (nat_lit 4) (nat_lit 5) cert60
          (nat_lit 1) cert57 cert59 cert78) (((((((@Arith.Scl.Rules.mul_rules true (@S) cert56)).2).2).2).2).1
          (@Arith.Scl.chainWW (@Arith.Scl.RealTerm.zero) (@_root_.HMul.hMul ℝ ℝ ℝ cert26 cert102 (@P)) (@S)
          (((((((@Arith.Scl.Rules.mul_rules true cert102 (@P))).2).2).2).2).1 ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit
          100) (@Arith.Scl.Rules.powEven (nat_lit 50)))).1 cert127) (@hs)) ((((((@Arith.Scl.Rules.inv_rules true
          cert43)).2).2).2).1 (((((((@Arith.Scl.Rules.mul_rules true (@P) cert42)).2).2).2).2).1 cert127
          ((@Arith.Scl.Rules.powEvenRules (@D) (nat_lit 6) (@Arith.Scl.Rules.powEven (nat_lit 3)))).1))))) (@_root_.Eq.refl
          (@_root_.Bool) true)))))) hus)

end OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

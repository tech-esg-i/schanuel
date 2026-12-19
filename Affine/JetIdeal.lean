module
public import Affine.SharpCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Affine.AtPoints

/-! # One higher-degree test detects every low-order equation

R is the local ring of the plane. Coordinates below order a give a linear
retraction onto a vector space of dimension prefixWidth h a. The only
multiplicative fact used is that the first nonzero homogeneous parts
multiply to a nonzero homogeneous part. The ideal I is the restriction
of equations of the image germ. No degree bound on a generator is used. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Sharp
open Module
open OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex
set_option maxHeartbeats 1800000

/-- Modulo the image of μ, the kernel of the induced test lies in F. -/
theorem one_step {Q T U : Type}
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup U] [Module ℂ U]
    (F : Submodule ℂ Q) (φ : Q →ₗ[ℂ] T) (μ : U →ₗ[ℂ] T)
    (inj : Function.Injective μ) (lift : ∀ x, φ x ∈ LinearMap.range μ → x ∈ F) :
    finrank ℂ Q + finrank ℂ U ≤ finrank ℂ F + finrank ℂ T := by
  let ψ := (LinearMap.range μ).mkQ.comp φ
  have ker_le : LinearMap.ker ψ ≤ F := by
    intro x hx
    apply lift x
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range μ)).mp (LinearMap.mem_ker.mp hx)
  have k := Submodule.finrank_mono ker_le
  have t := Submodule.finrank_le (LinearMap.range ψ)
  have q := ψ.finrank_range_add_finrank_ker
  have a := (LinearMap.range μ).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj inj] at a
  omega

abbrev Jets (h a : ℕ) := Fin (prefixWidth h a) → ℂ

/-- The truncation includes terms of total degree strictly below a.
The map put inserts a Taylor polynomial. -/
structure Taylor (h : ℕ) (R : Type) [CommRing R] [Algebra ℂ R] where
  cut (a : ℕ) : R →ₗ[ℂ] Jets h a
  put (a : ℕ) : Jets h a →ₗ[ℂ] R
  back (a : ℕ) (v : Jets h a) : cut a (put a v) = v
  nested {a b : ℕ} (hab : a ≤ b) (f : R) : cut a (put b (cut b f)) = cut a f
  leading {d b : ℕ} {f g : R} :
    cut (d+1) f ≠ 0 → cut b g ≠ 0 → cut (d+b) (f*g) ≠ 0

namespace Taylor
variable {h : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] (T : Taylor h R)
    (I : Submodule ℂ R)

theorem dropped {a b : ℕ} (hab : a ≤ b) {f : R} (zero : T.cut b f = 0) :
    T.cut a f = 0 := by
  rw [← T.nested hab f,zero,map_zero,map_zero]

def project (d a : ℕ) : Jets h (d+1) →ₗ[ℂ] Jets h a := (T.cut a).comp (T.put (d+1))

/-- The kernel of restriction modulo the image ideal and order a. -/
def flag (d a : ℕ) : Submodule ℂ (Jets h (d+1)) :=
  (I.map (T.cut a)).comap (T.project d a)

def dims (d i : ℕ) := finrank ℂ (T.flag I d (i+1))

theorem jet_dim (h a : ℕ) : finrank ℂ (Jets h a) = prefixWidth h a := by
  simp [Jets]

theorem degree_dim (h d : ℕ) : finrank ℂ (Jets h (d+1)) = size h d := by
  simp [prefixWidth]

/-- If a restriction is visible through degree d, multiply it by
polynomials of degree strictly below a−d. -/
theorem times_injective {d : ℕ} {f : R} (seen : T.cut (d+1) f ≠ 0) (a : ℕ) :
    Function.Injective
      ((T.cut a).comp ((LinearMap.mul ℂ R f).comp (T.put (a-d)))) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_cases lo : a ≤ d
  · funext k
    have : k.val < prefixWidth h (a-d) := k.isLt
    simp [Nat.sub_eq_zero_of_le lo,prefixWidth] at this
  by_contra ne
  have nz : T.cut (a-d) (T.put (a-d) x) ≠ 0 := by rw [T.back]; exact ne
  have bad := T.leading seen nz
  rw [show d+(a-d)=a by omega] at bad
  exact bad (LinearMap.mem_ker.mp hx)

/-- The image of multiplication lies in the ideal after truncation.
This supplies all the finite-dimensional data for one step. -/
theorem maps {d : ℕ} {f : R} (mem : f ∈ I) (seen : T.cut (d+1) f ≠ 0)
    (ideal : ∀ g ∈ I, ∀ x, g*x ∈ I) (m i : ℕ) :
    size h m + prefixWidth h (i+1-d) ≤ T.dims I m i + prefixWidth h (i+1) := by
  let μ := (T.cut (i+1)).comp ((LinearMap.mul ℂ R f).comp (T.put (i+1-d)))
  have lift (x : Jets h (m+1)) (hx : T.project m (i+1) x ∈ LinearMap.range μ) :
      x ∈ T.flag I m (i+1) := by
    obtain ⟨v,hv⟩ := hx
    exact ⟨f * T.put (i+1-d) v,ideal f mem _,hv⟩
  have bound := one_step (T.flag I m (i+1)) (T.project m (i+1)) μ (T.times_injective seen _) lift
  rw [degree_dim,jet_dim,jet_dim] at bound
  exact bound

theorem ordinary {d : ℕ} (zero : ∀ f ∈ I, T.cut (d+1) f = 0) (i : ℕ) :
    T.dims I d i = size h d - size h i := by
  let a := min (i+1) (d+1)
  have ai : a ≤ i+1 := min_le_left _ _
  have ad : a ≤ d+1 := min_le_right _ _
  have eq : T.flag I d (i+1) = LinearMap.ker (T.project d a) := by
    ext v
    change T.cut (i+1) (T.put (d+1) v) ∈ I.map (T.cut (i+1)) ↔
      T.cut a (T.put (d+1) v) = 0
    constructor
    · rintro ⟨f,hf,hv⟩
      rw [← T.nested ai (T.put (d+1) v),← hv,T.nested ai]
      exact T.dropped ad (zero f hf)
    · intro hv
      by_cases small : i ≤ d
      · rw [show a = i+1 by unfold a; omega] at hv
        rw [hv]
        exact Submodule.zero_mem _
      · rw [show a = d+1 by unfold a; omega,T.back] at hv
        rw [hv,map_zero,map_zero]
        exact Submodule.zero_mem _
  have sur : Function.Surjective (T.project d a) := by
    intro v
    refine ⟨T.cut (d+1) (T.put a v),?_⟩
    change T.cut a (T.put (d+1) (T.cut (d+1) (T.put a v))) = v
    rw [T.nested ad,T.back]
  have bal := (T.project d a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,degree_dim,jet_dim] at bal
  rw [dims,eq]
  rcases le_total i d with hi | hi
  · rw [show a = i+1 by unfold a; omega] at bal ⊢
    simp only [prefixWidth,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at bal
    omega
  · rw [show a = d+1 by unfold a; omega] at bal ⊢
    simp only [prefixWidth,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at bal
    have := mono h hi
    omega

end Taylor

/-- The test degree and length precede the point, dimension, ring and
ideal. For each such point the conclusion covers every order at once. -/
theorem ideal_test (C : ℝ) (d N : ℕ) :
    ∃ m b : ℕ, 0 < m ∧ 0 < b ∧
    ∀ h : ℕ, h ≤ N → ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (T : Taylor h R) (I : Submodule ℂ R), (∀ g ∈ I, ∀ x, g*x ∈ I) →
      average (size h m) (T.dims I m) b ≤ C*m →
      (∀ f ∈ I, T.cut (d+1) f = 0) ∧
      (∀ i, T.dims I d i = size h d - size h i) ∧
      ∀ n : ℕ, average (size h d) (T.dims I d) n ≤ (h:ℝ)*d/(h+1) ∧
        ∀ e : ℝ, 0 < e → e ≤ 1 → average (size h d) (T.dims I d) n ≤ ((3-e)/e)*d := by
  obtain ⟨m,b,hm,hb,exclude⟩ := choose_test C d N
  refine ⟨m,b,hm,hb,?_⟩
  intro h hh R _ _ T I ideal budget
  have zero (f : R) (hf : f ∈ I) : T.cut (d+1) f = 0 := by
    by_contra seen
    exact exclude h d hh le_rfl (T.dims I m) budget
      (fun i _ => T.maps I hf seen ideal m i)
  have eq : T.dims I d = fun i => size h d - size h i := funext (T.ordinary I zero)
  refine ⟨zero,T.ordinary I zero,?_⟩
  intro n
  rw [eq]
  exact ⟨ordinary_bound h d n,fun _ hp hu => prescribed h d n hp hu⟩

end Schanuel.Sheet.Sharp

#print axioms Schanuel.Sheet.Sharp.one_step
#print axioms Schanuel.Sheet.Sharp.Jets
#print axioms Schanuel.Sheet.Sharp.Taylor
#print axioms Schanuel.Sheet.Sharp.Taylor.dropped
#print axioms Schanuel.Sheet.Sharp.Taylor.project
#print axioms Schanuel.Sheet.Sharp.Taylor.flag
#print axioms Schanuel.Sheet.Sharp.Taylor.dims
#print axioms Schanuel.Sheet.Sharp.Taylor.jet_dim
#print axioms Schanuel.Sheet.Sharp.Taylor.degree_dim
#print axioms Schanuel.Sheet.Sharp.Taylor.times_injective
#print axioms Schanuel.Sheet.Sharp.Taylor.maps
#print axioms Schanuel.Sheet.Sharp.Taylor.ordinary
#print axioms Schanuel.Sheet.Sharp.ideal_test

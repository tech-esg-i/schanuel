/- Modified from OpenAI, openai/math. A one-sided length bound for the selected probe. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Bound
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Transport
import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction
import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Maps

/-!
# Packing moment evaluations

The packing inequality holds up to the arithmetic depth and is stable under addition of
depths. Extending it to the required bandwidth gives `PackingBound` by choosing a sample point
of minimal evaluation length.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Growth Growth.LimitState Filter Places PolyAction ArithmeticPlane Kummer DiskDiagram MovingFlags
open scoped Matrix Alphabet

/-- To bound the target length it suffices to have a quasi-additive
section modulo a thin error. The source only needs a lower anchor. -/
public theorem length_of_section [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    {a : LimitState B X} {b : LimitState B Y} {f : ∀ i, X i → Y i}
    (arr : Map f a b) (lo : anchor B X 0 ≤ a)
    (sec : ∃ g : ∀ i, Y i → X i, B.QuasiAdditive g ∧
      B.Near (fun i y => f i (g i y)) (fun _ y => y)) :
    length b ≤ length a := by
  obtain ⟨g,q,h⟩ := sec
  have le : b ≤ back g 0 a := map_id_iff'.mp ((arr.comp (map_back q 0 a)).of_near h)
  refine (length_mono le).trans ?_
  have bound := D_back q 0 a (anchor B X 0)
  rw [back_anchor q, D_of_le lo, D_of_le (le_back q 0 a), length_anchor, length_anchor] at bound
  simpa using bound

section

variable [StateSpace.Facts]
variable {ι V : Type} [Fintype V] {R : DiagramScale ι V} (S : Center R)

abbrev States (R : DiagramScale ι V) (b : ℕ → ℕ) (α : Type) [Finite α] :=
  ∀ v, Register (R.batch v) (fun i => b (R.k i)) α

/-- Packing ascribed to probes u in a specified bandwidth. Dropping the condition
that the target bound is attained within the grades simplifies the induction. -/
def Pack (u : V → ι → Matrix V Unit ℤ_[2]) (b : ℕ → ℕ) : Prop :=
  ∀ (B : Bandwidth R b) (x : States R b V) (r : States R b Unit),
    S.Related (B.wire V) x → (∀ v, Band 0 1 (x v)) → (∀ v, Band 0 1 (r v)) →
    (∀ v, Map (fun i => ⇑(ComplexDigits.pAct _ (u v i)ᵀ)) (x v) (r v)) →
    ∀ w, ∑ v, length (B := R.batch v) (r v) ≤ length (x w)

/-- Base case. -/
theorem pack_const (u : V → ι → Matrix V Unit ℤ_[2]) (M : ℕ → Matrix V V ℤ)
    (b : ℕ → ℕ)
    (acts : ∀ v, ∀ᶠ i in R.U,
      ComplexDigits.pAct (b (R.k i)) (u v i)ᵀ =
      ComplexDigits.iAct _ ((M (R.k i)).submatrix id (fun _ : Unit => v))ᵀ)
    (sec : ∃ g : ∀ i, ComplexDigits (b (R.k i)) V → ComplexDigits (b (R.k i)) V,
      R.QuasiAdditive g ∧
      R.Near (fun i y => ComplexDigits.iAct _ (M (R.k i))ᵀ (g i y)) (fun _ y => y)) :
    Pack S u b := by
  intro B x r rel hx band arr w
  -- Transfer all probes to packet w.
  let f (v : V) k := ComplexDigits.iAct (b k) ((M k).submatrix id (fun _ : Unit => v))ᵀ
  let p (v : V) : States R b Unit :=
    fun j => forward (fun i => ⇑(f v (R.k i))) 1 (x j)
  have rp v : S.Related (B.wire Unit) (p v) := S.forward rel (B.wire Unit) (f v) 1
  have le (v) : r v ≤ p v v := by
    unfold p
    apply Map.le_forward _ (band v).upper
    exact (arr v).congr_eventually ((acts v).mono fun _ h t => DFunLike.congr_fun h t)
  -- Combined arrow leads to a product.
  have all : Map (fun i => ⇑(ComplexDigits.iAct _ (M (R.k i))ᵀ)) (x w)
      (Register.lineup (fun v => p v w)) := by
    rw [Register.map_to_lineup]
    intro v
    exact map_forward (f := fun i => ⇑(f v (R.k i))) (.of_additive fun _ => map_add _) 1 _
  calc
    _ ≤ ∑ v, length (p v w) := Finset.sum_le_sum fun v _ =>
      (length_mono (le v)).trans_eq (S.length_eq (rp v) v w)
    _ ≤ _ := by
      rw [← Register.length_lineup]
      exact length_of_section all (hx w).lower sec

/-- Glue two bands by grading. -/
theorem pack_add (u : V → ι → Matrix V Unit ℤ_[2]) {a b : ℕ → ℕ}
    (ha : Pack S u a) (hb : Pack S u b) : Pack S u (a+b) := by
  intro W x r rel hx hr arr w
  have A : Bandwidth R a := W.mono (.of_forall fun _ => Nat.le_add_right ..)
  have B : Bandwidth R b := W.mono (.of_forall fun _ => Nat.le_add_left ..)
  let e (α : Type) i : ComplexDigits ((a+b) (R.k i)) α ≃ ComplexDigits (a (R.k i)) α × ComplexDigits (b (R.k i)) α :=
    ComplexDigits.chart _ _ rfl α
  have tile (α) : Tile (e α) := fun _ => ComplexDigits.goodChart ..
  have rq : S.Related (A.wire V) (fun v => gradeQuotient (e V) (x v)) := by
    erw [← funext (fun v => forward_proj_of_le (tile V) (hx v).upper)]
    exact S.forward rel (A.wire V) (fun k => (ComplexDigits.goodChart (a k) (b k) rfl V).proj) 1
  have rk : S.Related (B.wire V) (fun v => gradeKernel (e V) (x v)) := by
    erw [← funext (fun v => back_incl_of_le (tile V) (hx v).lower)]
    exact S.back rel (B.wire V) (fun k => (ComplexDigits.goodChart (a k) (b k) rfl V).incl) 0
  simp_rw [← length_grade (tile Unit), ← length_grade (tile V), Finset.sum_add_distrib]
  apply add_le_add
  · apply ha A _ _ rq (fun v => (hx v).gradeQuotient (tile V)) (fun v => (hr v).gradeQuotient (tile Unit))
    exact fun v => (arr v).gradeQuotient (tile V) (tile Unit)
      (.of_eventually (.of_forall fun _ t => proj_pAct _ _ rfl _ t))
  · apply hb B _ _ rk (fun v => (hx v).gradeKernel (tile V)) (fun v => (hr v).gradeKernel (tile Unit))
    exact fun v => (arr v).gradeKernel (tile V) (tile Unit)
      (.of_eventually (.of_forall fun _ t => (incl_pAct _ _ rfl _ t).symm))

/-- If a depth establishes packing, so do all bands of comparable width. -/
theorem pack_extend (u : V → ι → Matrix V Unit ℤ_[2]) (d : ℕ → ℕ)
    (base : ∀ a, (∀ᶠ i in R.U, a (R.k i) ≤ d (R.k i)) → Pack S u a)
    (m : ℕ) {a : ℕ → ℕ} (h : ∀ᶠ i in R.U, a (R.k i) ≤ 2^m * d (R.k i)) :
    Pack S u a := by
  induction m generalizing a with
  | zero => exact base a (by simpa using h)
  | succ m ih =>
    simp_rw [pow_succ', mul_assoc] at h
    rw [show a = (fun k => a k / 2) + (fun k => a k - a k / 2)
      from funext fun k => by simp only [Pi.add_apply]; omega]
    apply pack_add S u <;> apply ih <;> filter_upwards [h] <;> intros <;> omega

theorem pack_bound [Nonempty V] (u : V → ι → Matrix V Unit ℤ_[2]) (b : ℕ → ℕ)
    (pack : Pack S u b) (B : Bandwidth R b)
    (x : States R b V) (rel : S.Related (B.wire V) x) (hx : ∀ v, Band 0 1 (x v)) :
    ∃ v, Fintype.card V *
      length (forward (fun i => ⇑(ComplexDigits.pAct _ (u v i)ᵀ)) 1 (x v)) ≤ length (x v) := by
  let r : States R b Unit :=
    fun v => forward (fun i => ⇑(ComplexDigits.pAct _ (u v i)ᵀ)) 1 (x v)
  let val : V → RealGerm R.U := fun v => length (r v)
  obtain ⟨v,-,hv⟩ := Finset.exists_min_image _ val Finset.univ_nonempty
  use v
  calc
    _ = ∑ _w : V, val v := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ w, val w := Finset.sum_le_sum hv
    _ ≤ _ := pack B x r rel hx
      (fun j => (hx j).forward (.of_additive fun _ => map_add _))
      (fun _ => map_forward (.of_additive fun _ => map_add _) 1 _) v

end

public theorem packet_bound [StateSpace.Facts] {ι I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : IntermediateField ℚ ℂ} {y z : Option I → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) (d : ℕ) {R : DiagramScale ι (Mon J d)}
    (ht : Tendsto R.k R.U U)
    (hw : ∀ᶠ i in R.U, R.weight i = (Real.log (P.k (R.k i)))⁻¹)
    {b : ℕ → ℕ} (B : Bandwidth R b) (S : Center R)
    (σ : Mon J d → ι → Arch)
    (mem : ∀ v, ∀ᶠ i in R.U, σ v i ∈ P.packet (R.k i) (samplePoints J d v))
    (x : (B.wire (Mon J d)).States id) (rel : S.Related (B.wire (Mon J d)) x)
    (hx : ∀ v, Band 0 1 (x v)) :
    ∃ v, Fintype.card (Mon J d) *
      length (forward (fun i => ⇑(ComplexDigits.pAct _ (packetColumn P d (R.k i) (σ v i))ᵀ))
        1 (x v)) ≤ length (x v) := by
  let u := fun v i => packetColumn P d (R.k i) (σ v i)
  have pack : Pack S u b := by
    obtain ⟨m,hm⟩ := depth_rate P B hw
    apply pack_extend S u P.d _ m hm
    intro a ha
    apply pack_const S u (fun k => sampleMatrix J d (P.p k))
    · intro v
      filter_upwards [mem v, ha] with i h h'
      exact packetColumn_action P d h h'
    · obtain ⟨r,h,small⟩ := sampleCost_rate P d ht hw
      refine section_iAct _ r h _ _ (fun i => sample_inverse J d _) small ?_
      exact .of_forall fun i => sampleCost_ne J d (by exact_mod_cast (P.pos (R.k i)).ne')
  exact pack_bound S u b pack B x rel hx

/-- Select one obstructing sample before pricing the jet certificate. -/
public theorem probe [StateSpace.Facts] {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {K : IntermediateField ℚ ℂ} {y z : Option I → K} {U : Ultrafilter ℕ}
      (P : ApproxData J y z U) (d : ℕ) {R : DiagramScale ι (Mon J d)}
      (ht : Tendsto R.k R.U U)
      (hw : ∀ᶠ i in R.U, R.weight i = (Real.log (P.k (R.k i)))⁻¹)
      {b : ℕ → ℕ} (B : Bandwidth R b) (S : Center R)
      (σ : Mon J d → ι → Arch)
      (mem : ∀ v, ∀ᶠ i in R.U, σ v i ∈ P.packet (R.k i) (samplePoints J d v))
      (s : Mon J d → ι → ℤ_[2]ˣ)
      (x : (B.wire (Mon (Option I) d)).States id)
      (band : ∀ v, Band 0 1 (x v))
      (rel : S.Related (B.wire (Mon (Option I) d)) (fun v => relabel
        (fun i => (Specialization.returning _ (momentTransport d (χ (σ v i)) (s v i)
          (P.b (R.k i) (σ v i)))).toEquiv) (x v))) :
    ∃ v, ¬ (
        let y := forward (fun i =>
          ⇑(ComplexDigits.iAct (b (R.k i)) (momentMap d (P.p (R.k i) : ℤ) (P.W (R.k i)))ᵀ)) 1 (x v)
        length y < Fintype.card (Mon J d) *
          length (forward (fun i => ⇑(ComplexDigits.iAct (b (R.k i)) (evalColumn d 0)ᵀ)) 1 y)) := by
  let probe : States R b (Mon J d) :=
    fun v => restrictedState P d R.k _ (relabel
      (fun i => (Specialization.returning _ (packetAction P d (R.k i) (σ v i) (s v i))).toEquiv) (x v))
  obtain ⟨v,le⟩ := packet_bound P d ht hw B S σ mem probe
    (S.forward rel (B.wire (Mon J d)) (fun k => ComplexDigits.iAct _ (packetMap P d k)ᵀ) 1)
    (fun v => ((band v).relabel (.addEquiv _)).forward (.of_additive fun _ => map_add _))
  exact ⟨v, fun gap => not_lt.mpr le (gap_restrictedState P d (mem v) (s v) (x v) gap)⟩

public theorem PackingBound.of_estimates : PackingBound := by
  constructor
  intro _ ι I J _ _ _ _ K y z U P d R ht hw b B S σ mem s x band rel gap
  obtain ⟨v,stop⟩ := probe P d ht hw B S σ mem s x band rel
  exact stop (gap v)

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.probe

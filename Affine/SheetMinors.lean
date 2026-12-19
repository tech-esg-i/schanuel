module
public import Affine.SheetRing
/-! Apply the scalar gap to the determinants. The integral moment matrix
is evaluated over the same coefficient ring as the fixed jet tests. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1500000
open Filter Module Places Approximation Topology
namespace Chart

variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}
    (C : PacketSequence good y z i₀) (ℓ : K → T)
    (hk : ∀ i, (C.day i).k = S.k (v i))

omit [Fintype ι] [DecidableEq ι] in
include hk in
theorem bounded_map (D : ℕ) (a : Mon (Option ι) D) (b : Mon (Pivots C.J) D) :
    (fun i => momentMap D ((C.day i).p : ℤ) (C.day i).W a b) ∈ U S v hv := by
  have ev : ∀ᶠ i in atTop, ((C.day i).k : ℝ)^C.c i ≤ scale S v i := by
    filter_upwards [C.cheap.eventually (ge_mem_nhds S.hξ.1)] with i hi
    unfold scale
    rw [← hk i]
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast one_le_two.trans (C.day i).large) hi
  let p : U S v hv := ⟨fun i => ((C.day i).p : ℤ),1,ev.mono fun i hi => by
    rw [pow_one,Int.norm_eq_abs]
    simpa using (C.day i).p_size.trans hi⟩
  let W : Matrix (Option ι) (Pivots C.J) (U S v hv) := Matrix.of fun l j =>
    ⟨fun i => (C.day i).W l j,1,ev.mono fun i hi => by
      rw [pow_one,Int.norm_eq_abs]
      exact ((C.day i).W_size l j).trans hi⟩
  have eq : (fun i => momentMap D ((C.day i).p : ℤ) (C.day i).W a b) =
      (momentMap D p W a b).val := by
    funext i
    exact congrArg (fun B => B a b)
      (map_momentMap D p W (atIndex _ (grows S v hv) i)).symm
  exact eq.symm ▸ (momentMap D p W a b).property

variable {g : Reader K} (hg : Reads y z g)
    (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))

omit [DecidableEq ι] in
include hv hk hg slot in
theorem test_entry (A : Test ι K D) (a : Mon (Option ι) D) (b : Mon (Pivots C.J) D) :
    (fun i t => system C g A i (coords S v ℓ i t) a b) ∈ rational S v hv := by
  let R := rational S v hv
  let F (u : Mon (Option ι) D) : SectionFun S v := fun i t =>
    g (A a u) (coords S v ℓ i t) * ((momentMap D ((C.day i).p : ℤ) (C.day i).W u b : ℤ) : ℂ)
  have mem : ∑ u, F u ∈ R := by
    apply R.sum_mem
    intro u _
    exact R.mul_mem (entry S v hv ℓ slot (hg (A a u)))
      (coefficient S v hv ⟨_,bounded_map S v hv C hk D u b⟩)
  convert mem using 1
  ext i t
  simp [system,Matrix.mul_apply,Finset.sum_apply,F]

theorem det_mem {s : ℕ} (M : ∀ i, Point S v i → Matrix (Fin s) (Fin s) ℂ)
    (entries : ∀ a b, (fun i t => M i t a b) ∈ rational S v hv) :
    (fun i t => (M i t).det) ∈ rational S v hv := by
  let R := rational S v hv
  let N : Matrix (Fin s) (Fin s) R := Matrix.of fun a b => ⟨_,entries a b⟩
  have eq : (fun i t => (M i t).det) = N.det.val := by
    funext i t
    let e : R →+* ℂ := ((Pi.evalRingHom _ t).comp (Pi.evalRingHom _ i)).comp R.subtype
    exact (e.map_det N).symm
  exact eq.symm ▸ N.det.property

omit [DecidableEq ι] in
include hv hk hg slot in
theorem all_minors (A : Test ι K D) :
    ∀ᶠ i in atTop, ∀ a b : Point S v i, ∀ (s : ℕ)
      (f : Fin s → Mon (Option ι) D) (k : Fin s → Mon (Pivots C.J) D),
      ((system C g A i (coords S v ℓ i a)).submatrix f k).det = 0 ↔
      ((system C g A i (coords S v ℓ i b)).submatrix f k).det = 0 := by
  let B := fun i t => system C g A i (coords S v ℓ i t)
  have ev : ∀ᶠ i in atTop, ∀ s ∈ Finset.range (card (Mon (Pivots C.J) D)+1),
      ∀ (f : Fin s → Mon (Option ι) D) (k : Fin s → Mon (Pivots C.J) D), ∀ a b,
      ((B i a).submatrix f k).det = 0 ↔ ((B i b).submatrix f k).det = 0 := by
    refine (eventually_all_finset _).mpr fun s _ => eventually_all.mpr fun f =>
      eventually_all.mpr fun k => ?_
    exact vanishing S v hv (det_mem S v hv (fun i t => (B i t).submatrix f k)
      (fun a b => test_entry S v hv C ℓ hk hg slot A (f a) (k b)))
  filter_upwards [ev] with i hi a b s f k
  by_cases le : s ≤ card (Mon (Pivots C.J) D)
  · exact hi s (Finset.mem_range.mpr (Nat.lt_succ_of_le le)) f k a b
  have zero (t) : ((B i t).submatrix f k).det = 0 := by
    by_contra ne
    exact le (((B i t).le_rank_iff_minor s).mpr ⟨f,k,ne⟩ |>.trans (B i t).rank_le_card_width)
  exact iff_of_true (zero a) (zero b)

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.bounded_map
#print axioms Schanuel.Sheet.Chart.test_entry
#print axioms Schanuel.Sheet.Chart.det_mem
#print axioms Schanuel.Sheet.Chart.all_minors

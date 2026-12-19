module
public import Affine.OnBase
public import Affine.PolynomialOrder

@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

namespace Chart
open OAI.NumberTheory.Transcendence.Analytic
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}
    (C : PacketSequence good y z i₀)
variable (ℓ : K → T)
    (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))
    (samp : ∀ i b, (C.day i).sample b = S.w (v i) (x ∘ j) (ℓ b))
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))

/-- Choice of a full set of independent parameters, with its analytic
branch. No analytic identification theorem is included in this record. -/
structure View (K : IntermediateField ℚ ℂ) where
  B : Type
  [finite : Fintype B]
  [dec : DecidableEq B]
  b : B → K
  basis : IsTranscendenceBasis ℚ b
  G : K →+* HolOs (K.val ∘ b)
  at_base : ∀ a, HolRing.value (G a) = (a:ℂ)
  coordinate : ∀ i, G (b i) = HolOs.coord (K.val ∘ b) i

attribute [instance] View.finite View.dec

omit [DecidableEq ι] in
theorem view_exists (adv : Counterexample y z K.val.toRingHom) : Nonempty (View K) := by
  classical
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis ℚ K
  have : Finite B := Cardinal.mk_lt_aleph0_iff.mp (by
    rw [hB.cardinalMk_eq_trdeg,adv.trdeg]; exact Cardinal.natCast_lt_aleph0)
  let := Fintype.ofFinite B
  have : Finite (Set.range y ∪ Set.range z : Set K) :=
    ((Set.finite_range y).union (Set.finite_range z)).to_subtype
  obtain ⟨G,at_base,coord⟩ := Base.analytic_lift K.val.toRingHom hB _ adv.generated
  exact ⟨⟨B,Subtype.val,hB,G,at_base,coord⟩⟩

variable (V : View K) (g : Reader K)

theorem View.derivations (V : View K) :
    ∃ δ : V.B → Derivation ℚ K K,
      (∀ i j, δ i (V.b j) = if i=j then 1 else 0) ∧
      Submodule.span K (Set.range δ) = ⊤ := by
  choose δ a using fun i => Fields.exists_derivation V.basis.1
    (fun j => if i = j then (1 : K) else 0)
  refine ⟨δ,a,top_unique fun D _ => ?_⟩
  have eq : D = ∑ i, D (V.b i) • δ i := by
    refine Fields.deriv_ext V.basis (fun j => ?_)
    symm
    rw [← Derivation.coeFnAddMonoidHom_apply,map_sum,Finset.sum_apply]
    simp [a]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

def step (h : d ≤ D) (l i : ℕ) (p : Point S v i) :=
  induced (Base.jets V.G y z (z none) D l (parameters S v ℓ g V.b ⟨i,p⟩))
    (affMat D (plane (C.day i)) 0).mulVecLin (cut (Pivots C.J) ℂ h).mulVecLin

def analyticMean (h : d ≤ D) (n i : ℕ) (p : Point S v i) :=
  average (card (Mon (Pivots C.J) d))
    (fun l => finrank ℂ (step S v C ℓ V g h l i p)) n

omit [DecidableEq ι] in
theorem kernel_scale (A : Test ι K D) (i : ℕ) (u : K → ℂ) :
    (system C g A i u).mulVecLin.ker =
      (A.map (fun x => g x u)).mulVecLin.ker.comap
        (affMat D (plane (C.day i)) 0).mulVecLin := by
  let P := C.day i
  have nz : (P.p:ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have e : P.W.map (Int.castRingHom ℂ) = (P.p:ℂ) • plane P := by
    ext a b
    simp [plane,mul_div_cancel₀ _ nz]
  have eq : (momentMap D (P.p:ℤ) P.W).map (Int.castRingHom ℂ) =
      (P.p:ℂ)^D • affMat D (plane P) 0 := by
    rw [map_momentMap,e,show Int.castRingHom ℂ (P.p:ℤ) = (P.p:ℂ) by simp,momentMap_eq]
  ext w
  unfold system
  rw [eq,LinearMap.mem_ker,Submodule.mem_comap,LinearMap.mem_ker,mulVecLin_apply,
      mulVecLin_apply,mulVecLin_apply,← mulVec_mulVec,smul_mulVec,mulVec_smul,
      smul_eq_zero,or_iff_right (pow_ne_zero D nz)]

include hv slot samp adv ht

theorem step_eq (hg : Reads y z g) (h : d ≤ D)
    (A : ℕ → Test ι K D) (test : Tests y z D A) (l : ℕ) :
    ∀ᶠ i in atTop, ∀ p, step S v C ℓ V g h l i p =
      induced (system C g (A l) i (coords S v ℓ i p)).mulVecLin.ker
        LinearMap.id (cut (Pivots C.J) ℂ h).mulVecLin := by
  obtain ⟨δ,unit,gen⟩ := V.derivations
  have idn := Base.identification V.G V.basis V.coordinate δ unit y z adv.y_ne
    (z none) (adv.z_ne none) gen D l (A l) (test l)
  have e := (parameter_limit S v hv ℓ slot g hg V.b).eventually idn
  have f : ∀ᶠ p in Tail S v, ∀ a k, readAt S v ℓ g p (A l a k) =
      Base.ev V.G (parameters S v ℓ g V.b p) (A l a k) :=
    eventually_all.mpr fun a => eventually_all.mpr fun k =>
      on_base S v hv C ℓ slot samp adv ht g hg V.basis V.G V.at_base V.coordinate _
  filter_upwards [eventually_comap.mp (e.and f)] with i hi p
  obtain ⟨kernel,entries⟩ := hi ⟨i,p⟩ rfl
  have mat : (A l).map (fun x => g x (coords S v ℓ i p)) =
      (A l).map (Base.ev V.G (parameters S v ℓ g V.b ⟨i,p⟩)) := Matrix.ext entries
  rw [step,induced_eq,induced_eq,kernel_scale,mat,kernel]
  rfl

theorem mean_eq (hg : Reads y z g) (h : d ≤ D)
    (A : ℕ → Test ι K D) (test : Tests y z D A) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ p, analyticMean S v C ℓ V g h n i p = orderMean C S v ℓ g h A n i p := by
  have e := (eventually_all_finset (Finset.range n)).mpr fun l _ =>
    step_eq S v hv C ℓ slot samp adv ht V g hg h A test l
  filter_upwards [e] with i hi p
  unfold analyticMean orderMean SheetMean average
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  dsimp only
  rw [hi l hl p]
  rfl

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.View
#print axioms Schanuel.Sheet.Chart.view_exists
#print axioms Schanuel.Sheet.Chart.View.derivations
#print axioms Schanuel.Sheet.Chart.step
#print axioms Schanuel.Sheet.Chart.analyticMean
#print axioms Schanuel.Sheet.Chart.kernel_scale
#print axioms Schanuel.Sheet.Chart.step_eq
#print axioms Schanuel.Sheet.Chart.mean_eq

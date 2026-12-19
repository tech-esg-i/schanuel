module
public import Affine.SheetPolynomial

/-! Rational functions on shrinking charts. The equality of zero
patterns comes from clearing denominators and applying the single gap
to the numerator. No estimate for matrix inverses is required. -/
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

abbrev SectionFun := ∀ i, Point S v i → ℂ

def rational : Subring (SectionFun S v) where
  carrier := {u | ∃ P Q : Poly S v hv, ∀ᶠ i in atTop, ∀ z : Point S v i,
    realize S v hv i z Q ≠ 0 ∧ u i z = realize S v hv i z P / realize S v hv i z Q}
  zero_mem' := ⟨0,1,.of_forall fun _ _ => by simp⟩
  one_mem' := ⟨1,1,.of_forall fun _ _ => by simp⟩
  neg_mem' := by
    rintro f ⟨P,Q,h⟩
    refine ⟨-P,Q,h.mono fun i hi z => ?_⟩
    exact ⟨(hi z).1, by simp [(hi z).2,neg_div]⟩
  add_mem' := by
    rintro f g ⟨P,Q,h⟩ ⟨R,L,k⟩
    refine ⟨P*L+Q*R,Q*L,?_⟩
    filter_upwards [h,k] with i hi ki z
    simp only [Pi.add_apply,(hi z).2,(ki z).2,map_mul,map_add]
    exact ⟨mul_ne_zero (hi z).1 (ki z).1,div_add_div _ _ (hi z).1 (ki z).1⟩
  mul_mem' := by
    rintro f g ⟨P,Q,h⟩ ⟨R,L,k⟩
    refine ⟨P*R,Q*L,?_⟩
    filter_upwards [h,k] with i hi ki z
    simp only [Pi.mul_apply,(hi z).2,(ki z).2,map_mul]
    exact ⟨mul_ne_zero (hi z).1 (ki z).1,div_mul_div_comm ..⟩

theorem vanishing {u : SectionFun S v} (mem : u ∈ rational S v hv) :
    ∀ᶠ i in atTop, ∀ a b : Point S v i, u i a = 0 ↔ u i b = 0 := by
  obtain ⟨P,Q,h⟩ := mem
  filter_upwards [h,gap S v hv P] with i hi fixed a b
  rw [(hi a).2,(hi b).2,div_eq_zero_iff,div_eq_zero_iff,
      or_iff_left (hi a).1,or_iff_left (hi b).1]
  exact fixed a b

theorem inverse {u : SectionFun S v} (mem : u ∈ rational S v hv)
    (ne : ∀ᶠ i in atTop, ∀ z, u i z ≠ 0) :
    (fun i z => (u i z)⁻¹) ∈ rational S v hv := by
  obtain ⟨P,Q,h⟩ := mem
  refine ⟨Q,P,?_⟩
  filter_upwards [h,ne] with i hi nz z
  obtain ⟨_,e⟩ := hi z
  exact ⟨fun a => nz z (by rw [e,a,zero_div]),by rw [e,inv_div]⟩

theorem coefficient (a : U S v hv) :
    (fun i (_ : Point S v i) => (a.val i : ℂ)) ∈ rational S v hv := by
  refine ⟨MvPolynomial.C a,1,.of_forall fun i z => ?_⟩
  rw [map_one,div_one]
  refine ⟨one_ne_zero,?_⟩
  change _ = MvPolynomial.aeval _ (MvPolynomial.map _ _)
  rw [MvPolynomial.map_C,MvPolynomial.aeval_C]
  rfl

variable {K : IntermediateField ℚ ℂ} (ℓ : K → T)
def coords (i : ℕ) (z : Point S v i) (b : K) := S.w (v i) z.val (ℓ b)

include hv in
theorem approaches {b : K} (e : x (ℓ b) = (b:ℂ)) :
    Near (coords S v ℓ) b (fun u => u b) := by
  have lim : Tendsto (fun i => Real.exp (-((S.k (v i):ℝ) ^ (1 + S.ξ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop (by linarith [S.hξ.1] : 0 < 1+S.ξ)).comp
        (tendsto_natCast_atTop_atTop.comp (S.scales.comp hv))))
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    apply eventually_comap.mpr
    filter_upwards [lim.eventually (gt_mem_nhds he)] with i hi p eq
    subst i
    rw [← e]
    exact ((dist_le_pi_dist _ _ (ℓ b)).trans ((S.sheet _).close _ p.2.property)).trans_lt hi
  · apply Eventually.of_forall
    intro i
    have cont : Continuous (fun z : Point S v i => S.w (v i) z.val) :=
      continuousOn_iff_continuous_domRestrict.mp (S.sheet (v i)).analytic.continuousOn
    exact (continuous_apply (ℓ b)).comp cont

theorem entry {s : Set K} (slot : ∀ b ∈ s, x (ℓ b) = (b:ℂ))
    {b : K} {f : (K → ℂ) → ℂ} (reg : Regular s b f) :
    (fun i z => f (coords S v ℓ i z)) ∈ rational S v hv := by
  induction reg with
  | input b _ =>
    refine ⟨MvPolynomial.X (ℓ b),1,.of_forall fun i z => ?_⟩
    rw [map_one,div_one]
    refine ⟨one_ne_zero,?_⟩
    change _ = MvPolynomial.aeval _ (MvPolynomial.map _ _)
    rw [MvPolynomial.map_X,MvPolynomial.aeval_X]
    rfl
  | rat q =>
    have a := coefficient S v hv (q.num : U S v hv)
    have b := coefficient S v hv (q.den : U S v hv)
    have den : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [Rat.cast_def,div_eq_mul_inv]
    exact (rational S v hv).mul_mem a
      (inverse S v hv b (.of_forall fun i z => by simp [den]))
  | add _ _ ih jh => exact (rational S v hv).add_mem ih jh
  | mul _ _ ih jh => exact (rational S v hv).mul_mem ih jh
  | @inv b f ne reg ih =>
    have nz : (b:ℂ) ≠ 0 := by exact_mod_cast ne
    have near := reg.near (coords S v ℓ) (fun a ha => approaches S v hv ℓ (slot a ha))
    have ev := eventually_comap.mp (near.1.eventually (eventually_ne_nhds nz))
    exact inverse S v hv ih (ev.mono fun i hi z => hi ⟨i,z⟩ rfl)

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.SectionFun
#print axioms Schanuel.Sheet.Chart.rational
#print axioms Schanuel.Sheet.Chart.vanishing
#print axioms Schanuel.Sheet.Chart.inverse
#print axioms Schanuel.Sheet.Chart.coefficient
#print axioms Schanuel.Sheet.Chart.coords
#print axioms Schanuel.Sheet.Chart.approaches
#print axioms Schanuel.Sheet.Chart.entry

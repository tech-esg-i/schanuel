module
public import Affine.LogPlane

/-! Any unbounded set of exceptions on the prescribed sheets produces
a sequence of exceptions with the same pivots, with the original plane
at each selected scale. No estimate on the flag enters this lemma. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Paper
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open Filter Places Approximation Orbit Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000

variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j)
    {ι : Type} {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} (ℓ : K → T)

/-- Height control along the actual scale map. The harmless factor four
is included so that the same inequality applies after marking. -/
def Small (u R : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, 4 * (R i : ℝ) ≤ (S.k (u i) : ℝ)^c

/-- All the arithmetic information needed to extract a sequence. -/
def Ready (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι) (η : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
    ∀ (R : ℕ) (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R),
      4 * (R : ℝ) ≤ (S.k n : ℝ)^c →
      ∃ P : ScalePacket good y z i₀ s.J η c, P.k = S.k n ∧
        (∀ a, P.sample a = S.w n (x ∘ j) (ℓ a)) ∧
        P.p = 4*s.p ∧ P.W = (4:ℤ) • s.W

variable [Fintype ι]

theorem ready (adj : Adjustable good)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range j) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, Ready S ℓ good y z i₀ η := by
  let : PacketBound := @Places.PacketBound.of_estimates
  exact Approximation.all_days (y:=y) (z:=z) (i₀:=i₀) adj S ℓ slot hit

/-- The conclusion concerns the full sequence, even when the pivot
set and the dimension of the plane change from day to day. -/
theorem lift_all {η : ℝ} (margin : η ∈ Set.Ioo (0:ℝ) 1)
    (serve : Ready S ℓ good y z i₀ η)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) (R : ℕ → ℕ) (size : Small S u R)
    (s : ∀ i, SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) (u i) (R i))
    (want : ℕ → (J : Finset ι) → Matrix (Option ι) (Pivots J) ℂ → Prop)
    (check : ∀ (C : PacketSequence good y z i₀) (v : ℕ → ℕ),
      C.η = η → Tendsto v atTop atTop →
      (∀ i, (C.day i).k = S.k (v i)) →
      (∀ i a, (C.day i).sample a = S.w (v i) (x ∘ j) (ℓ a)) →
      ∀ᶠ i in atTop, want (v i) C.J (Chart.plane (C.day i))) :
    ∀ᶠ i in atTop, want (u i) (s i).J (LogPlane.matrix (s i)) := by
  classical
  by_contra bad
  let e (r : ℕ) := 1 / ((r : ℝ) + 1)
  have failed (r : ℕ) : ∃ (J : Finset ι) (P : ScalePacket good y z i₀ J η (e r)),
      r ≤ P.k ∧ ∃ n, r ≤ n ∧ P.k = S.k n ∧
        (∀ a, P.sample a = S.w n (x ∘ j) (ℓ a)) ∧ ¬ want n J (Chart.plane P) := by
    by_contra no
    apply bad
    have pos : 0 < e r := by unfold e; positivity
    filter_upwards [hu.eventually (serve (e r) pos),size (e r) pos,
      hu.eventually (eventually_ge_atTop r),
      (S.scales.comp hu).eventually (eventually_ge_atTop r)] with i ok small hi hk
    obtain ⟨P,eq,samp,hp,hw⟩ := ok _ (s i) small
    have same : Chart.plane P = LogPlane.matrix (s i) := by
      ext a b : 1
      simp only [Chart.plane,LogPlane.matrix,Matrix.of_apply,hp,hw,Matrix.smul_apply,
        smul_eq_mul,Int.cast_mul,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_div_mul_left _ _ (by norm_num : (4:ℂ) ≠ 0)
    rw [← same]
    exact Classical.byContradiction fun h => no ⟨_,P,(show r ≤ S.k (u i) from hk).trans_eq eq.symm,u i,hi,eq,samp,h⟩
  choose slots witness using failed
  obtain ⟨J,inf⟩ := Finite.exists_infinite_fiber slots
  choose g hgJ hg using (Set.infinite_coe_iff.mp inf).exists_gt
  have run (n : ℕ) : ∃ P : ScalePacket good y z i₀ J η (e (g n)), n ≤ P.k ∧
      ∃ i, n ≤ i ∧ P.k = S.k i ∧ (∀ a, P.sample a = S.w i (x ∘ j) (ℓ a)) ∧
        ¬ want i J (Chart.plane P) := by
    rw [← (show slots (g n) = J from hgJ n)]
    obtain ⟨P,hP,i,hi,k,samp⟩ := witness (g n)
    exact ⟨P,(hg n).le.trans hP,i,(hg n).le.trans hi,k,samp⟩
  choose day grows w using run
  choose v hv hk hw using w
  let C : PacketSequence good y z i₀ := ⟨J,η,margin,e ∘ g,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun n => (hg n).le) tendsto_id),day,grows⟩
  obtain ⟨i,hi⟩ := (check C v rfl (tendsto_atTop_mono hv tendsto_id) hk
    (fun i => (hw i).1)).exists
  exact (hw i).2 hi

/-- Such inputs exist on an entire tail of every given family. -/
theorem orbit_tail (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (adv : Counterexample y z K.val.toRingHom) :
    ∃ N : ℕ, ∃ R : ℕ → ℕ, Small S (fun i => N+i) R ∧
      ∀ i, Nonempty (SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) (N+i) (R i)) := by
  let : SheetOrbits := @_root_.Schanuel.Estimates.sheet_orbits
  obtain ⟨A,ha⟩ := SheetOrbits.has S (ℓ ∘ z) (ℓ ∘ y)
    ((slot _ (.inr ⟨none,rfl⟩)).trans adv.tau) (by
      intro i
      rw [Function.comp_apply,Function.comp_apply,slot _ (.inr ⟨i,rfl⟩),slot _ (.inl ⟨i,rfl⟩)]
      exact adv.exp i)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  refine ⟨N,fun i => (2*S.H (N+i))^A,?_,fun i => hN _ (Nat.le_add_right N i)⟩
  intro c hc
  have grow : Tendsto (fun i : ℕ => N+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  let a := c / (A + 1)
  have pos : 0 < a := by unfold a; positivity
  have eq : a + a*A = c := by unfold a; field_simp; ring
  suffices h : ∀ᶠ n in atTop, 4 * (((2*S.H n)^A : ℕ) : ℝ) ≤ (S.k n : ℝ)^c from
    grow.eventually h
  filter_upwards [S.subpower a pos,
    ((tendsto_rpow_atTop pos).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop (4 * (2:ℝ)^A))] with n h h'
  have hp : (0:ℝ) < S.k n := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide) (S.k_large n))
  push_cast
  rw [mul_pow,← mul_assoc,← eq,Real.rpow_add hp,Real.rpow_mul_natCast hp.le]
  exact mul_le_mul h' (pow_le_pow_left₀ (by positivity) h A) (by positivity) (by positivity)

end Schanuel.Sheet.Paper

#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.all_days
#print axioms Schanuel.Sheet.Paper.Small
#print axioms Schanuel.Sheet.Paper.Ready
#print axioms Schanuel.Sheet.Paper.ready
#print axioms Schanuel.Sheet.Paper.lift_all
#print axioms Schanuel.Sheet.Paper.orbit_tail

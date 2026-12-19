module
public import Affine.ReceiverFlag
public import Affine.MeanOrder

/-! The numerical mean and its specialization. A single sequence works
for all fixed d, D, n and all conjugates, once the test matrices are fixed. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Filter Module Places
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) {d D m : ℕ}


def average (q : ℕ) (r : ℕ → ℕ) (n : ℕ) : ℝ :=
  (↑(∑ l ∈ Finset.range n, r l) : ℝ) / q

def cost (η : ℝ) (a : ℕ) : ℝ := 4/η - 1/((a:ℝ)+1)

def Paid : Prop := ∀ d D, ∀ h : d ≤ D, ∀ m : ℕ, Bound P (P.η/4) h m

omit [DecidableEq ι] in
theorem mean_le (paid : Paid P) (h : d ≤ D) (n : ℕ) :
    average (card (Mon J d)) (fun l => finrank P.M (flag P h l)) n ≤ cost P.η (card J) * d := by
  have pos : (0 : ℝ) < (card (Mon J d) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : Mon J d)⟩)
  have hp := P.margin.1
  have nn : 0 ≤ cost P.η (card J) := by
    rw [cost,sub_nonneg,div_le_div_iff₀ (by positivity) hp]
    linarith [P.margin.2,Nat.cast_nonneg (α:=ℝ) (card J)]
  cases n with
  | zero => simpa [average] using mul_nonneg nn (Nat.cast_nonneg (α:=ℝ) d)
  | succ m =>
    simp only [average,flag_dim,div_le_iff₀ pos]
    apply le_of_mul_le_mul_left _ (div_pos hp (show (0:ℝ) < 4 by norm_num))
    have e : P.η/4 * (cost P.η (card J)*d*card (Mon J d)) =
        expense (card J) (P.η/4) * d * card (Mon J d) := by
      rw [cost,expense]
      field_simp
    rw [e]
    exact paid d D h m

def values (h : d ≤ D) (A : ℕ → Test ι K D) (i : ℕ) (σ : Arch) (l : ℕ) :=
  finrank ℂ (received P h (A l) i σ)

theorem stable (h : d ≤ D) {A : ℕ → Test ι K D} (a : Tests y z D A) (n : ℕ) :
    ∀ᶠ i in U, ∀ σ : Arch, ∀ l < n, values P h A i σ l = finrank P.M (flag P h l) := by
  have e : ∀ᶠ i in U, ∀ l ∈ Finset.range n, ∀ σ : Arch,
      values P h A i σ l = finrank P.M (flag P h l) :=
    (eventually_all_finset _).mpr fun l _ => specialize P h _ l (a l)
  exact e.mono fun i hi σ l hl => hi l (Finset.mem_range.mpr hl) σ

theorem all_arch (paid : Paid P) (h : d ≤ D) {A : ℕ → Test ι K D}
    (a : Tests y z D A) (n : ℕ) :
    ∀ᶠ i in U, ∀ σ : Arch,
      average (card (Mon J d)) (values P h A i σ) n ≤ cost P.η (card J) * d := by
  filter_upwards [stable P h a n] with i hi
  intro σ
  have eq := Finset.sum_congr (s₁:=Finset.range n) rfl
    (fun l hl => hi σ l (Finset.mem_range.mp hl))
  rw [average,eq]
  exact mean_le P paid h n

abbrev Family (_y _z : Option ι → K) := ∀ D, ℕ → Test ι K D

theorem family_exists (y z : Option ι → K) :
    ∃ A : Family y z, ∀ D, Tests y z D (A D) :=
  Classical.axiomOfChoice (tests_exist y z)

def Exact (A : Family y z) (i t : ℕ) : Prop :=
  ∀ d D l : Fin (t+1), ∀ h : d.val ≤ D.val, ∀ σ : Arch,
    values P h (A D) i σ l = finrank P.M (flag P h l)

/-- One sequence of specializations for all fixed finite tests.
The selected scale is at least t. No choice depends on an embedding. -/
theorem diagonal_sequence (A : Family y z) (a : ∀ D, Tests y z D (A D)) :
    ∃ v : ℕ → ℕ, Tendsto (P.k ∘ v) atTop atTop ∧ ∀ t, Exact P A (v t) t := by
  have ev (t : ℕ) : ∀ᶠ i in U, Exact P A i t := by
    unfold Exact
    exact eventually_all.mpr fun d => eventually_all.mpr fun D =>
      eventually_all.mpr fun l => eventually_all.mpr fun h =>
        specialize P h _ l.val (a D.val l.val)
  choose v hv using fun t =>
    ((P.k_grows.eventually (eventually_ge_atTop t)).and (ev t)).exists
  exact ⟨v, tendsto_atTop_mono (f:=id) (fun t => (hv t).1) tendsto_id, fun t => (hv t).2⟩

omit [DecidableEq ι] in
theorem along (paid : Paid P) (A : Family y z) (v : ℕ → ℕ) (ok : ∀ t, Exact P A (v t) t)
    (h : d ≤ D) (n : ℕ) (σ : ℕ → Arch) :
    limsup (fun t => average (card (Mon J d)) (values P h (A D) (v t) (σ t)) n) atTop ≤
      cost P.η (card J) * d := by
  have eq : (fun t => average (card (Mon J d)) (values P h (A D) (v t) (σ t)) n)
      =ᶠ[atTop] (fun _ => average (card (Mon J d)) (fun l => finrank P.M (flag P h l)) n) := by
    filter_upwards [eventually_ge_atTop D,eventually_ge_atTop n] with t ht hn
    unfold average
    congr 2
    apply Finset.sum_congr rfl
    intro l hl
    have lt := Finset.mem_range.mp hl
    exact ok t ⟨d,by omega⟩ ⟨D,by omega⟩ ⟨l,by omega⟩ h (σ t)
  rw [limsup_congr eq,limsup_const]
  exact mean_le P paid h n

def ReceivingBound : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (J : Type) [Fintype J] [DecidableEq J] (K : IntermediateField ℚ ℂ)
      (y z : Option ι → K) (U : Ultrafilter ℕ) (P : ApproxData J y z U),
      (∀ n, good (P.μ n)) → ∀ A : Family y z, (∀ D, Tests y z D (A D)) →
      ∃ v : ℕ → ℕ, Tendsto (P.k ∘ v) atTop atTop ∧
        ∀ d D, ∀ h : d ≤ D, ∀ n, ∀ σ : ℕ → Arch,
        limsup (fun t => average (card (Mon J d)) (values P h (A D) (v t) (σ t)) n) atTop ≤
          cost P.η (card J) * d

theorem receiving (q : UniformCut) : ReceivingBound := by
  obtain ⟨good,adj,all⟩ := q
  refine ⟨good,adj,?_⟩
  intro ι _ _ J _ _ K y z U P hp A a
  obtain ⟨v,tend,eq⟩ := diagonal_sequence P A a
  exact ⟨v,tend,fun _ _ h n σ => along P (all ι J K y z U P hp) A v eq h n σ⟩

end Schanuel.Sheet

#print axioms Schanuel.Sheet.average
#print axioms Schanuel.Sheet.cost
#print axioms Schanuel.Sheet.Paid
#print axioms Schanuel.Sheet.mean_le
#print axioms Schanuel.Sheet.values
#print axioms Schanuel.Sheet.stable
#print axioms Schanuel.Sheet.all_arch
#print axioms Schanuel.Sheet.Family
#print axioms Schanuel.Sheet.family_exists
#print axioms Schanuel.Sheet.Exact
#print axioms Schanuel.Sheet.diagonal_sequence
#print axioms Schanuel.Sheet.along
#print axioms Schanuel.Sheet.ReceivingBound
#print axioms Schanuel.Sheet.receiving

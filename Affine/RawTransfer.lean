module
public import Affine.ConnectedRanks
public import Affine.LiteralFlag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A direct transfer on arbitrary connected sheets

This proof does not need a polynomial-gap family or an orbit. The two
restriction matrices come from the jet test on I_D and A_d + I_D.
At each fixed level it suffices to separate their nonzero minors from zero.
The arithmetic input is a single selection of points for the whole flag. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Paper
open Filter Module Matrix
set_option maxHeartbeats 1600000

/-- The entire last step, abstracted from the way points were selected.
The weight allowance is twice the measured degree d. -/
theorem from_const {X : ℕ → Type} (M : ∀ i, X i → ℝ) {e : ℝ} (he : 0 < e) (d : ℕ)
    (fixed : ∀ᶠ i in atTop, ∀ a b : X i, M i a = M i b)
    (packet : ∃ a : ∀ i, X i, limsup (fun i => M i (a i)) atTop ≤
      ((3-e)/(2*e))*(2*(d:ℝ))) (p : ∀ i, X i) :
    limsup (fun i => M i (p i)) atTop ≤ ((3-e)/e)*d := by
  obtain ⟨a,h⟩ := packet
  have eq : (fun i => M i (p i)) =ᶠ[atTop] (fun i => M i (a i)) :=
    fixed.mono fun i hi => hi (p i) (a i)
  rw [limsup_congr eq]
  exact h.trans_eq (by field_simp)

namespace Chain
variable {X A J : Type} [TopologicalSpace X] [PreconnectedSpace X]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [Fintype J]

/-- A column presentation of the restriction to B. A spanning list suffices. -/
def Separated (B : Submodule ℂ A) (T : X → A →ₗ[ℂ] (J → ℂ)) : Prop :=
  ∃ (r : ℕ) (C : (Fin r → ℂ) →ₗ[ℂ] A) (M : X → Matrix J (Fin r) ℂ),
    LinearMap.range C = B ∧ (∀ x, (M x).mulVecLin = (T x).comp C) ∧
    Continuous M ∧ ∀ s (f : Fin s → J) (g : Fin s → Fin r),
      Gap (fun x => ((M x).submatrix f g).det)

omit [FiniteDimensional ℂ A] in
theorem image_dim (B : Submodule ℂ A) (T : X → A →ₗ[ℂ] (J → ℂ))
    (sep : Separated B T) (x y : X) :
    finrank ℂ (B.map (T x)) = finrank ℂ (B.map (T y)) := by
  obtain ⟨r,C,M,gen,rep,cont,gap⟩ := sep
  have rank (p : X) : finrank ℂ (B.map (T p)) = (M p).rank := by
    rw [Matrix.rank,rep,LinearMap.range_comp,gen]
  rw [rank,rank]
  have cmp (p q : X) : (M p).rank ≤ (M q).rank := by
    obtain ⟨f,g,ne⟩ := ((M p).le_rank_iff_minor _).mp le_rfl
    exact ((M q).le_rank_iff_minor _).mpr ⟨f,g,
      mt (zero_pattern (cont.matrix_submatrix f g).matrix_det (gap _ f g) q p).mp ne⟩
  exact le_antisymm (cmp x y) (cmp y x)

def width (I B : Submodule ℂ A) (T : A →ₗ[ℂ] (J → ℂ)) :=
  finrank ℂ (((LinearMap.ker T) ⊓ B).map I.mkQ)

omit [Fintype J] in
/-- A rank identity in additive form, without subtraction in ℕ. -/
theorem balance (I B : Submodule ℂ A) (sub : I ≤ B) (T : A →ₗ[ℂ] (J → ℂ)) :
    width I B T + finrank ℂ (B.map T) + finrank ℂ I =
      finrank ℂ B + finrank ℂ (I.map T) := by
  have w := I.mkQ.finrank_map_add_finrank_inf_ker (LinearMap.ker T ⊓ B)
  rw [Submodule.ker_mkQ,inf_assoc,inf_eq_right.mpr sub] at w
  have b := T.finrank_map_add_finrank_inf_ker B
  have i := T.finrank_map_add_finrank_inf_ker I
  rw [inf_comm] at b i
  unfold width
  omega

theorem constant_width (I B : Submodule ℂ A) (sub : I ≤ B)
    (T : X → A →ₗ[ℂ] (J → ℂ)) (a : Separated I T) (b : Separated B T) (x y : X) :
    width I B (T x) = width I B (T y) := by
  have e := balance I B sub (T x)
  rw [image_dim I T a x y,image_dim B T b x y] at e
  have f := balance I B sub (T y)
  omega

/-- The chain is I ≤ L + I. Here L is the included degree-d space. -/
def mean (I L : Submodule ℂ A) (T : ℕ → A →ₗ[ℂ] (J → ℂ)) (n : ℕ) :=
  average (finrank ℂ ((L ⊔ I).map I.mkQ)) (fun l => width I (L ⊔ I) (T l)) n

theorem all_points {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)] [∀ i, PreconnectedSpace (Y i)]
    {e : ℝ} (he : 0 < e) (d n : ℕ) (I L : ℕ → Submodule ℂ A)
    (T : ∀ i, Y i → ℕ → A →ₗ[ℂ] (J → ℂ))
    (gap : ∀ᶠ i in atTop, ∀ l < n,
      Separated (I i) (fun x => T i x l) ∧ Separated (L i ⊔ I i) (fun x => T i x l))
    (packet : ∃ a : ∀ i, Y i, limsup (fun i => mean (I i) (L i) (T i (a i)) n) atTop ≤
      ((3-e)/(2*e))*(2*(d:ℝ))) (p : ∀ i, Y i) :
    limsup (fun i => mean (I i) (L i) (T i (p i)) n) atTop ≤ ((3-e)/e)*d := by
  refine from_const (fun i x => mean (I i) (L i) (T i x) n) he d ?_ packet p
  filter_upwards [gap] with i hi x y
  unfold mean average
  refine congrArg (fun w : ℕ => (w:ℝ) / (finrank ℂ ((L i ⊔ I i).map (I i).mkQ) : ℝ))
    (Finset.sum_congr rfl ?_)
  intro l hl
  obtain ⟨a,b⟩ := hi l (Finset.mem_range.mp hl)
  exact constant_width _ _ le_sup_right (fun z => T i z l) a b x y

end Chain
end Schanuel.Sheet.Paper

#print axioms Schanuel.Sheet.Paper.from_const
#print axioms Schanuel.Sheet.Paper.Chain.Separated
#print axioms Schanuel.Sheet.Paper.Chain.image_dim
#print axioms Schanuel.Sheet.Paper.Chain.width
#print axioms Schanuel.Sheet.Paper.Chain.balance
#print axioms Schanuel.Sheet.Paper.Chain.constant_width
#print axioms Schanuel.Sheet.Paper.Chain.mean

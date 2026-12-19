/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import Affine.FiniteBounds
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Center
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep
import OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Mass

/-! # The total jet order on the arithmetic plane

A single pair of frames measures every step. Weight is kept at its
actual value b + degree. The dormant frame retains the same degrees on the plane. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking
open Fintype (card)

/-- Cost per column divided by polynomial degree. -/
def expense (q : ℕ) (δ : ℝ) := 1 - δ / ((q:ℝ)+1)

section Prices
variable {I D : Type} [Fintype I] [DecidableEq I] {d b N : ℕ}
    {u : Ultrafilter D} {k s : LogScale u}

/-- The moment maps are homogeneous, so the weights need no flattening. -/
def graded (b : ℕ) (w : I → ℂ) (A : Frame (Mon I d) (UltraGerm u ℂ)) : Profile u (Mon I d) :=
  ⟨fun i => b + i.val.degree, A, (Flags.logFrame b d w).map (constGerm u)⟩

lemma tame_graded (w : I → ℂ) {A : Frame (Mon I d) (UltraGerm u ℂ)}
    (bd : b+d ≤ N) (ha : ∀ i, A.degree i ≤ N)
    (mat : s.All .mild A.mat) (coor : s.All .mild A.coor) :
    (graded b w A).Tame k s N := by
  have bound (j : Mon I d) := (Nat.add_le_add_left j.le b).trans bd
  refine ⟨bound,ha,bound,mat,coor,LogScale.All.constGerm _,LogScale.All.constGerm _,?_⟩
  intro i j inv
  exact (congrArg (constGerm u) (Flags.logFrame_weighs b d w (i:=i) (j:=j) inv)).trans
    (map_zero _)

def oneRow (u : Ultrafilter D) (b d : ℕ) : Profile u Unit :=
  ⟨fun _ => b, ⟨fun _ => 0,1⟩, ⟨fun _ => b+d,1⟩⟩

lemma tame_oneRow (h : b+d ≤ N) : (oneRow u b d).Tame k s N :=
  ⟨fun _ => (Nat.le_add_right b d).trans h, fun _ => Nat.zero_le _, fun _ => h,
    LogScale.All.sub_one.toMild,LogScale.All.sub_one.toMild,
    LogScale.All.sub_one,LogScale.All.sub_one,ShiftGE.one⟩

/-- Price every degree once. -/
theorem price_graded (w : I → ℂ) {δ : ℝ} {A : Frame (Mon I d) (UltraGerm u ℂ)}
    (bd : b+d ≤ N) (le : ∀ i, A.degree i ≤ N)
    (excess : expense (card I) δ * d * card (Mon I d) < δ * (↑(∑ i, A.degree i) : ℝ))
    {a : ℕ → ℝ} (rate : Rate δ N a) :
    (graded b w A).degreeSum a < card (Mon I d) * (oneRow u b d).degreeSum a := by
  have cut : expense (card I) δ * d * card (Mon I d) < ∑ i, a (A.degree i) := by
    apply lt_of_lt_of_le excess
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => rate.initial _ (le i)
  have dorm (i : Mon I d) : δ * ((d:ℝ) - i.val.degree) ≤ a (b+d) - a (b+i.val.degree) := by
    have e : b + i.val.degree + (d-i.val.degree) = b+d := by have := i.le; omega
    have h := rate.shift (b+i.val.degree) (d-i.val.degree) (e.le.trans bd)
    rwa [e,Nat.cast_sub i.le] at h
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => dorm i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,real_mass] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simp [oneRow,graded,Profile.degreeSum,rate.base,Frame.map,Flags.logFrame,
    Finset.sum_sub_distrib]
  unfold expense at cut
  rw [one_div] at h
  rw [div_eq_mul_inv] at cut
  linarith only [cut,h]

end Prices

lemma via_wt {I L R : Type*} [Zero R]
    {w : I → ℕ} {w' : L → ℕ} {M : Matrix L I R}
    (h : ∀ i j, w j ≤ w' i) : PreservesWeights w w' M := by
  intro i j inv; dsimp only at inv; specialize h i j; omega

lemma via_deg {I L R : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    [CommRing R] {A : Frame I R} {B : Frame L R} {M : Matrix L I R}
    (h : ∀ i j, B.degree i ≤ A.degree j) : A.Arrow B M := by
  intro i j inv; dsimp only at inv; specialize h i j; omega

namespace Focus

variable {ι J D : Type} [Fintype ι] [Fintype J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} {P : ApproxData J y z U}
    {u : Ultrafilter D} (t : Focus P u)
    {k s : LogScale u}

lemma small_momentMap (d : ℕ) (h : t.Fits k s) :
    k.log.All .sub (momentMap d t.p t.W) :=
  momentMap_sub _ (t.p_small h.high) (t.W_small h.high)

lemma see_momentMap (d : ℕ) :
    (momentMap d t.p t.W).map (glow u) =
    t.see (den P ^ d) • affMat d (P.Q.map t.see) 0 := by
  rw [map_momentMap,t.see_W,← see_den,momentMap_eq,map_pow]

lemma as_seen (d : ℕ) :
    (momentMap d t.p t.W).map (glow u) =
    ((den P ^ d) • affMat d P.Q 0).map t.see := by
  rw [Matrix.map_smulₛₗ t.see t.see _ (map_mul t.see _), map_affMat_linear, see_momentMap]

lemma split_momentMap [DecidableEq J] [DecidableEq ι] (d b : ℕ) (k : LogScale u) :
    let R := (t.see (den P ^ d))⁻¹ • affMat d (proj P (UltraGerm u ℂ)) 0
    R * (momentMap d t.p t.W).map (glow u) = 1 ∧ k.log.All .sub R ∧
    PreservesWeights (fun j => b + j.val.degree) (fun i => b + i.val.degree) R := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have ne : t.see (den P ^ d) ≠ 0 :=
      (map_ne_zero t.see).mpr (pow_ne_zero d (den_ne _))
    rw [see_momentMap,Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ ne, ← affMat_mul_linear,
      ← proj_map P t.see, ← Matrix.map_mul, proj_left,
      Matrix.map_one _ (map_zero _) (map_one _), affMat_one]
  · rw [map_pow,see_den,← inv_pow, ← proj_map P (constGerm u (A:=ℂ)), ← map_affMat_linear]
    have hp : k.log.Sub (((glow u t.p)⁻¹)^d) :=
      Subring.pow_mem k.log.subRing (x:=(glow u t.p)⁻¹) t.p_inv d
    exact fun i j => hp.mul (k.log.sub_const _)

  · apply ShiftGE.smul
    intro i j lt
    by_contra ne
    have e := degree_eq_of_affMat ne
    dsimp only at lt
    omega

lemma map_evalColumn_zero {R S : Type*} [CommRing R] [CommRing S]
    {I : Type*} (d : ℕ) (f : R →+* S) :
    (evalColumn d (0 : I → R)).map f = evalColumn d 0 := by
  rw [map_evalColumn, show f ∘ (0 : I → R) = 0 from funext fun _ => map_zero _]

lemma momentMap_evalColumn (d : ℕ) :
    ((momentMap d t.p t.W) * evalColumn d 0).map (glow u) =
      t.see (den P ^ d) • (evalColumn d 0).map (constGerm u (A:=ℂ)) := by
  rw [Matrix.map_mul, see_momentMap, map_evalColumn_zero, map_evalColumn_zero, Matrix.smul_mul]
  congr 1
  ext i j
  change (affMat _ _ _ *ᵥ evalVec d _) i = evalVec d 0 i
  rw [affMat_mulVec_evalVec,mulVec_zero,zero_add]

variable [DecidableEq ι]
    {d b m : ℕ} {X : Profile u (Mon (Option ι) d)}

lemma from_lower (h : t.Fits k s) (p : JetProfile y z m b X) :
    (oneRow u b d).Arrow k s X (momentMap d t.p t.W * evalColumn d 0) := by
  refine Profile.Arrow.strict ((t.small_momentMap d h).mul ?_) (via_wt (fun i _ => by rw [p.weight]; exact Nat.le_add_right _ _)) ?_
    (via_deg (fun i _ => by rw [p.dormant]; exact Nat.add_le_add_left i.le b))
  · rw [← map_evalColumn_zero d (constGerm u (A:=ℤ))]
    exact .constGerm _
  obtain ⟨F,act,eval,-⟩ := p.steps
  rw [momentMap_evalColumn,act]
  apply Flags.arrow_smul
  intro i j inv
  rw [Frame.Twist, show (oneRow u b d).act.mat = 1 from rfl, Matrix.mul_one]
  apply Flags.mem_map eval (constGerm u) i
  change -(F.degree i : ℤ) - -((0:ℕ):ℤ) < 0 at inv
  change 0 < F.degree i
  omega

variable [DecidableEq J]

lemma pull_graded (h : t.Fits k s) (mid : IntermediateScale k s) (b : ℕ)
    {A : Frame (Mon (Option ι) d) P.M}
    {B : Frame (Mon J d) P.M}
    (inj : B.Inj A ((den P ^ d) • affMat d P.Q 0)) :
    (graded b (algebraMap K ℂ ∘ z ∘ P.pivot) (B.map t.see)).Inj k s (graded b (algebraMap K ℂ ∘ z) (A.map t.see)) (momentMap d t.p t.W) := by
  refine ⟨⟨t.small_momentMap d h, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j lt
    by_contra ne
    have e := momentMap_degree d t.p t.W ne
    dsimp only [graded] at lt
    omega
  · intro i j lt
    rw [as_seen]
    dsimp only [graded]
    rw [Flags.arrow_map inj.1 t.see (i:=i) (j:=j) (by
      change -((A.degree i : ℕ) : ℤ) - -(B.degree j : ℤ) < 0
      change B.degree j < A.degree i at lt
      omega)]
    exact k.good_zero
  · intro i j lt
    rw [see_momentMap]
    exact frame_forward b d (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ z ∘ P.pivot) _ _
      (t.mild h _) (fun _ _ => t.mild h _) (t.center_near h mid) i j lt
  · rw [as_seen]
    obtain ⟨R,arr,left⟩ := inj.2
    refine ⟨R.map t.see, ?_, fun _ _ => t.mild h _, Flags.arrow_map arr _⟩
    rw [← Matrix.map_mul,left,Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨left,sub,wt⟩ := t.split_momentMap d b k
    refine ⟨_,left,sub,wt,frame_back b d _ _ _ _ ?_⟩
    funext j
    exact congrFun (one_mulVec (constGerm u ∘ algebraMap K ℂ ∘ z)) (P.pivot j)

end Focus

lemma transport {I K D : Type} [Fintype I] [DecidableEq I] [Field K]
    {u : Ultrafilter D} {k : LogScale u} (h : K →+* ℂ) (X : Frame I ℂ)
    (U : Frame I K) (ok : X.Arrow (U.map h) 1)
    (f : K →+* UltraGerm u ℂ)
    (close : ∀ a, k.Tiny (f a - constGerm u (h a)))
    (i j) (inv : X.degree j < U.degree i) :
    k.Tiny (Frame.Twist (X.map (constGerm u)) (U.map f) 1 i j) := by
  have van : Frame.Twist X (U.map h) 1 i j = 0 := ok (by
    change -((U.degree i : ℕ) : ℤ) - -(X.degree j : ℤ) < 0
    omega)
  have small : k.All .tiny ((U.map f).coor - (U.map h).coor.map (constGerm u)) :=
    fun p q => close _
  have bound := small.tiny_mul (LogScale.All.constGerm X.mat).toMild i j
  rw [Frame.Twist,Matrix.mul_one] at van ⊢
  rw [Matrix.sub_mul, ← Matrix.map_mul, Matrix.sub_apply, Matrix.map_apply,
    van,map_zero,sub_zero] at bound
  exact bound

section
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    (P : ApproxData J y z U) {floor : ℝ}

/-- Actual plane codimension for the given sample data. -/
def missed (d m : ℕ) : ℕ :=
  card (Mon J d) - Module.finrank P.M (planeJet P.lift y z (P.lift (z none) • P.Q) d m)

/-- Total of the codimensions of the actual plane jets. -/
def total (d m : ℕ) : ℕ := ∑ l ∈ Finset.range (m+1), missed P d l

def Budget (δ : ℝ) (d m : ℕ) : Prop :=
  δ * (total P d m : ℝ) ≤ expense (card J) δ * d * card (Mon J d)

/-- Supply every profile from one actual chain, including its pullback and
its flag-preserving retraction. No auxiliary compatibility assumption. -/
theorem certificateOfExcess {d m : ℕ} (excess : ¬ Budget P floor d m)
    {D : Type} {u : Ultrafilter D} (t : Focus P u)
    {k s : LogScale u} {N b : ℕ} {X : Profile u (Mon (Option ι) d)}
    (fit : t.Fits k s) (mid : IntermediateScale k s) (mn : m+1 ≤ N) (bd : b+d ≤ N) (p : JetProfile y z m b X) :
    Certificate k s N floor X (momentMap d t.p t.W) (evalColumn d 0) := by
  obtain ⟨A,V,ha,hv,steps,split,width⟩ := simultaneous P.lift P.Q _ (Focus.proj_left P)
    (pow_ne_zero d (Focus.den_ne P)) m y z (z none) d
  have upper := fun i => (ha i).trans mn
  have lower := fun i => (hv i).trans mn
  refine ⟨_,_,_,?_,?_,tame_oneRow bd,?_,t.pull_graded fit mid b split,
    t.from_lower fit p,fun _ => price_graded _ (A:=V.map t.see) bd lower ?_⟩
  · exact tame_graded _ bd upper (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  · exact tame_graded _ bd lower (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  · refine ⟨.sub_one, ?_, ?_, ?_⟩
    · rw [p.weight]
      exact ShiftGE.one
    · obtain ⟨F,act,_,good⟩ := p.steps
      have ok : F.Arrow (A.map K.val.toRingHom) 1 := by
        apply arrow_of_mem (A:=A.map K.val.toRingHom) (m:=m) ha
        intro l hl v h
        rw [map_step (steps l hl),native_base,P.adv.tau]
        exact good l hl v h
      rw [act, Matrix.map_one _ (map_zero _) (map_one _)]
      intro i j inv
      exact transport K.val.toRingHom F A ok (t.see.comp P.lift) (t.close fit.high) i j inv
    · intro i j inv
      dsimp only [graded] at inv ⊢
      rw [← p.dormant] at inv ⊢
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      rw [Frame.twist_one,Matrix.one_apply_ne (show i ≠ j by rintro rfl; exact lt_irrefl _ inv)]
      exact s.good_zero
  · change _ < floor * (↑(∑ j, V.degree j) : ℝ)
    rw [width]
    exact lt_of_not_ge excess

/-- The pivot identity and the nonzero period let us use either
jet bound on the actual scaled plane. -/
private lemma plane_conditions :
    Algebra.trdeg ℚ K < (card (Option ι) : Cardinal) ∧
    Function.Injective (P.lift (z none) • P.Q).mulVecLin ∧
    (P.lift (z none) • P.Q).mulVecLin.range ⊔
      LinearMap.range (omega (vecMap P.lift y) (vecMap P.lift z)) = ⊤ := by
  have t0 := P.lift.injective.ne (P.adv.z_ne none)
  rw [map_zero] at t0
  refine ⟨?_, ?_, ?_⟩
  · rw [P.adv.trdeg]
    exact_mod_cast (by simp : card ι < card (Option ι))
  · intro v w e
    rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec] at e
    simpa [mulVec_mulVec,Focus.proj_left P] using
      congrArg (Matrix.mulVec (Focus.proj P P.M)) (smul_right_injective _ t0 e)
  · rw [show (P.lift (z none) • P.Q).mulVecLin = P.lift (z none) • P.Q.mulVecLin from
        map_smul toLin' _ _, LinearMap.range_smul _ _ t0, sup_comm, Matrix.range_mulVecLin]
    exact P.transverse

/-- Each actual jet section satisfies the count for any cutoff. -/
theorem missed_ge {d m h : ℕ} (hl : h ≤ d) :
    columns (card J) (card (Option ι)-card J) d h ≤
      missed P d m * Simplex.size (card (Option ι)-card J) h +
        Simplex.size (card (Option ι)-1) (m+h) := by
  obtain ⟨tr,inj,sup⟩ := plane_conditions P
  exact jet_lower P.lift y z tr _ inj sup d m h hl

/-- Use every transverse monomial. The starting columns now form the
entire ambient simplex. -/
theorem total_ge (d m : ℕ) :
    (m+1) * Simplex.size (card (Option ι)) d ≤
      total P d m * Simplex.size (card (Option ι)-card J) d +
        Simplex.size (card (Option ι)) (m+d) := by
  apply Simplex.aggregate Fintype.card_pos _ _ _ _ (missed P d)
  intro j
  have h := missed_ge P (m:=j) (le_refl d)
  rw [columns, slice_count, Fintype.card_fin,
    Nat.add_sub_of_le (Fintype.card_le_of_injective P.pivot P.pivot_injective)] at h
  exact h

/-- One finite pair contradicts any positive uniform rate. -/
theorem over_budget (pos : 0 < floor) :
    ∃ d m, ¬ Budget P floor d m := by
  let n := card (Option ι)
  let q := card J
  have hq : q ≤ n := Fintype.card_le_of_injective P.pivot P.pivot_injective
  obtain ⟨L,hL,slope⟩ := _root_.Schanuel.FiniteBounds.choose_slope q (n.choose q) pos
  let d := Simplex.degree n L
  refine ⟨d,2*L*d,?_⟩
  unfold Budget
  rw [Mon.card]
  exact _root_.Schanuel.FiniteBounds.certificate pos hq hL slope (total_ge P _ _)

omit [DecidableEq ι] [DecidableEq J] in
/-- The sum controls the last codimension even at m = 0. -/
theorem terminal_le (d m : ℕ) : (m+1) * missed P d m ≤ total P d m := by
  have decr (j : ℕ) (hj : j ∈ Finset.range (m+1)) : missed P d m ≤ missed P d j := by
    unfold missed planeJet sectionJet
    exact Nat.sub_le_sub_left (Submodule.finrank_mono (Submodule.comap_mono
      (vecSpan_mono P.lift (jet_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))))) _
  simpa [total] using Finset.sum_le_sum decr

private lemma scale_three {q D G : ℕ} (hj : q ≤ 3)
    (lt : (16*(q+1)-1) * 5000 * D < G*(q+1)) :
    ¬ (1/16:ℝ)*G ≤ expense q (1/16) * (5000:ℕ) * D := by
  unfold expense
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num at lt ⊢ <;> have h := (Nat.cast_lt (α:=ℝ)).mpr lt <;>
    push_cast at h <;> linarith only [h]

/-- The optional numerical comparison uses the same jet sections. -/
theorem over_three (hn : card (Option ι) = 3) :
    ¬ Budget P (1/16) 5000 179999 := by
  have hj := Fintype.card_le_of_injective P.pivot P.pivot_injective
  rw [hn] at hj
  unfold Budget
  rw [Mon.card]
  apply scale_three hj
  apply _root_.Schanuel.FiniteBounds.nine_groups hj (missed P 5000)
  intro h hl j
  have a := missed_ge P (m:=j) hl
  rw [hn,columns,column_count _ _ hl,Fintype.card_fin] at a
  exact a

end
end OAI.NumberTheory.Transcendence.Schanuel.JetBound

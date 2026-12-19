/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rank
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Mass
import OAI.NumberTheory.Transcendence.MumfordTate.F.Spectral
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords

/-!
# Codimension of a moment jet section

Each transverse shift acts on the largest allowed space of starting
monomials. Count that space exactly before subtracting the possible loss.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module
open Fintype (card)

variable {ι J R K F : Type*} [Fintype ι] [Fintype J] [Fintype R] [Field K] [Field F]

private lemma extend [DecidableEq ι] [DecidableEq (J ⊕ R)]
    (cardR : card J + card R = card ι)
    {A : Matrix ι J F}
    (inj : Function.Injective A.mulVecLin)
    {V : Submodule F (ι → F)}
    (sup : A.mulVecLin.range ⊔ V = ⊤) :
    ∃ (B : Matrix ι R F) (C : Matrix (J ⊕ R) ι F),
      A.fromCols B * C = 1 ∧ C * A.fromCols B = 1 ∧
      ∀ j, A.fromCols B *ᵥ Pi.single (.inr j) 1 ∈ V := by
  obtain ⟨W, sub, hc⟩ := (codisjoint_iff.mpr sup).symm.exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [LinearMap.finrank_range_of_inj inj, finrank_pi, finrank_pi] at dim
  obtain ⟨B, hB⟩ := MumfordTate.F.exists_range W (show finrank F W ≤ card R by omega)
  obtain ⟨C, hC⟩ := (A.fromCols B).mulVecLin.exists_rightInverse_of_surjective
    (by rw [range_fromCols,hB,hc.symm.sup_eq_top])
  have one : A.fromCols B * LinearMap.toMatrix' C = 1 := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact hC
  refine ⟨B, _, one, (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (by simpa))).mpr one, fun j => ?_⟩
  classical
  apply sub
  rw [mulVec_single_one, ← hB]
  exact ⟨_, mulVec_single_one B j⟩

private lemma finrank_low {l d : ℕ} (h : l ≤ d) :
    card (Mon J l) ≤ finrank F (low J F d l) := by
  let r : low J F d l →ₗ[F] Mon J l → F :=
    LinearMap.pi fun a => (LinearMap.proj ⟨a.val,a.le.trans h⟩).comp (low J F d l).subtype
  suffices Function.Surjective r by simpa using LinearMap.finrank_le_finrank_of_surjective this
  intro v
  let w := fun a : Mon J d => if ha : a.val.degree ≤ l then v ⟨a.val,ha⟩ else 0
  refine ⟨⟨w,fun a ha => dite_eq_right (not_le_of_gt ha)⟩, ?_⟩
  ext a
  change w _ = _
  exact dite_eq_left a.le

private lemma lower_from_low {l d : ℕ} (hl : l ≤ d)
    (V : Submodule F (Mon J d → F)) :
    Simplex.size (card J) l ≤ (card (Mon J d) - finrank F V) +
      finrank F ↥(low J F d l ⊓ V) := by
  let L := low J F d l
  have tl : card (Mon J l) ≤ finrank F L := finrank_low hl
  have add := Submodule.finrank_sup_add_finrank_inf_eq L V
  have full := (L ⊔ V).finrank_le
  rw [finrank_pi] at full
  rw [Mon.card] at tl
  change Simplex.size (card J) l ≤ finrank F L at tl
  change Simplex.size (card J) l ≤ (card (Mon J d) - finrank F V) + finrank F ↥(L ⊓ V)
  omega

/-- Restrict a monomial to the two sets of variables. -/
def separate (J R : Type*) [Fintype J] [Fintype R] (d : ℕ) :
    Mon (R ⊕ J) d ≃ Σ u : Mon R d, Mon J (d-u.val.degree) := by
  let e : (R ⊕ J →₀ ℕ) ≃ (R →₀ ℕ) × (J →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp
  have deg (v : R ⊕ J →₀ ℕ) : v.degree = (e v).1.degree + (e v).2.degree := by
    simp only [Finsupp.degree_eq_sum,Fintype.sum_sum_type]; rfl
  have bound (x : Mon (R ⊕ J) d) := (deg x.val).symm.le.trans x.le
  have back (a : R →₀ ℕ) (b : J →₀ ℕ) :
      (e.symm (a,b)).degree = a.degree + b.degree := by rw [deg, e.apply_symm_apply]
  refine
    { toFun := fun x => ⟨⟨_, (Nat.le_add_right ..).trans (bound x)⟩,
        ⟨_, Nat.le_sub_of_add_le' (bound x)⟩⟩
      invFun := fun ⟨u,v⟩ => ⟨e.symm (u.val,v.val),by
        rw [back]; have := u.le; have := v.le; omega⟩
      left_inv := fun x => Mon.ext (e.symm_apply_apply x.val)
      right_inv := ?_ }
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  apply Sigma.ext (Mon.ext (congrArg Prod.fst (e.apply_symm_apply (u,v))))
  have aux {a b : ℕ} {i : Mon J a} {j : Mon J b} (eq : a = b) (h : i.val = j.val) :
      HEq i j := by subst b; exact heq_of_eq (Mon.ext h)
  exact aux (by simp only [e.apply_symm_apply]) (congrArg Prod.snd (e.apply_symm_apply (u,v)))

/-- The sum of the allowed starting dimensions counts every ambient monomial once. -/
theorem slice_count (R : Type*) [Fintype R] (q d : ℕ) :
    (∑ u : Mon R d, Simplex.size q (d-u.val.degree)) = Simplex.size (q+card R) d := by
  have h := (Fintype.card_congr (separate (Fin q) R d)).symm
  rw [Fintype.card_sigma] at h
  simpa only [Mon.card,Fintype.card_fin,Fintype.card_sum,Nat.add_comm (card R) q,
    Simplex.size] using h

/-- Number of possible starting columns, before imposing any conditions. -/
def columns (q r d h : ℕ) :=
  ∑ u : Mon (Fin r) h, Simplex.size q (d-u.val.degree)

/-- An exact finite sum for every transverse cutoff h ≤ d. -/
theorem column_count (R : Type*) [Fintype R] (q : ℕ) {h d : ℕ} (hd : h ≤ d) :
    (∑ u : Mon R h, Simplex.size q (d-u.val.degree)) =
      Simplex.slices q (card R) h (d-h) := by
  have expand (u : Mon R h) : Simplex.size q (d-u.val.degree) =
      ∑ i ∈ Finset.range (q+1), Nat.multichoose (d-h) (q-i) *
        Simplex.size i (h-u.val.degree) := by
    rw [show d-u.val.degree = (h-u.val.degree)+(d-h) by have := u.le; omega,
        Simplex.translate]
    simp only [Simplex.slices,add_zero]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,slice_count,Simplex.slices]

/-- A slice loses at most the codimension of the whole plane section. -/
private lemma account {d h r W : ℕ}
    (V : Submodule F (Mon J d → F))
    (cap : (∑ u : Mon (Fin r) h, finrank F ↥(low J F d (d-u.val.degree) ⊓ V)) ≤ W) :
    columns (card J) r d h ≤
      (card (Mon J d)-finrank F V) * Simplex.size r h + W := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun u : Mon (Fin r) h => fun _ =>
    lower_from_low (Nat.sub_le d u.val.degree) V)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id, Nat.mul_comm (card (Mon (Fin r) h)), Mon.card (σ:=Fin r), Fintype.card_fin] at e
  exact e.trans (Nat.add_le_add_left cap _)

variable [CharZero K] [CharZero F]

/-- The preimage of the order-`m` logarithmic jet along the plane `z + Q * v` after
scalar extension from `K` to `F`. -/
def planeJet (i : K →+* F) (y z : ι → K) (Q : Matrix ι J F)
    (d m : ℕ) : Submodule F (Mon J d → F) :=
  sectionJet (vecSpan i (jet d y z m)) (vecMap i z) Q

/-- A single-order estimate with a variable degree allowance for every shift. -/
theorem jet_lower (i : K →+* F) (y z : ι → K) (tr : Algebra.trdeg ℚ K < card ι)
    (Q : Matrix ι J F) (inj : Function.Injective Q.mulVecLin)
    (sup : Q.mulVecLin.range ⊔ LinearMap.range (omega (vecMap i y) (vecMap i z)) = ⊤)
    (d m h : ℕ) (hl : h ≤ d) :
    columns (card J) (card ι-card J) d h ≤
      (card (Mon J d) - finrank F (planeJet i y z Q d m)) * Simplex.size (card ι-card J) h +
        Simplex.size (card ι - 1) (m+h) := by
  let n := card ι
  have hn : 0 < n := Nat.cast_pos.mp (bot_le.trans_lt tr)
  have hr : Algebra.trdeg ℚ K ≤ ((n-1 : ℕ) : Cardinal) := by
    rwa [← Cardinal.lt_natCast_add_one_iff, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have jc : card J ≤ n := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  classical
  let R := Fin (n-card J)

  have cardR : card J + card R = n := by simpa [R] using Nat.add_sub_of_le jc
  let : LinearOrder (J ⊕ R) := linearOrderOfSTO WellOrderingRel
  let : DecidableEq (J ⊕ R) := LinearOrder.toDecidableEq
  obtain ⟨B,C,inv₁,inv₂,dir⟩ := extend cardR inj sup
  have zc := count (d:=d) (fun k => vecSpan i (jet d y z k))
    (fun _ _ le => vecSpan_mono i (jet_mono le))
    (vecMap i y) (vecMap i z) (fun _ D _ => nabla_mem_vecSpanJet i D)
    Q B C inv₁ inv₂ dir hl m
  rw [finrank_vecSpan] at zc
  exact account (h:=h) _ (zc.trans (jet_width hr ..))

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

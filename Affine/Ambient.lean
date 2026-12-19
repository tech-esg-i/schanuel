module

public import Affine.Rank

@[expose] public section

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 700000

/- Schanuel.ScalarRetraction -/
/-! Algebraic scalar retraction. Restriction of an ambient derivation may
take values outside the smaller field. A linear functional on the values
can retain any chosen nonzero derivative. -/
namespace Schanuel.ScalarRetraction
noncomputable section
variable {k F E : Type} [Field k] [Field F] [Field E]

theorem dual (F : Type) [Field F] [Algebra F E] (x : E) (hx : x ≠ 0) :
    ∃ r : E →ₗ[F] F, r x = 1 := by
  let f := LinearMap.toSpanSingleton F E x
  have hi : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro b hb
    exact (smul_eq_zero.mp (show b • x = 0 from hb)).resolve_right hx
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective hi
  exact ⟨r,by simpa [f] using LinearMap.congr_fun hr 1⟩

variable [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

def down (r : E →ₗ[F] F) (D : Derivation k E E) : Derivation k F F :=
  r.compDer (D.compAlgebraMap F)

theorem down_apply (r : E →ₗ[F] F) (D : Derivation k E E) (x : F) :
    down r D x = r (D (algebraMap F E x)) := rfl

theorem scalar (r : E →ₗ[F] F) (x : F) (y : E) :
    r (algebraMap F E x * y) = x * r y := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem retract (r : E →ₗ[F] F) (hr : r 1 = 1) (x : F) :
    r (algebraMap F E x) = x := by
  simpa only [mul_one,hr] using scalar r x 1

theorem difference (r : E →ₗ[F] F) (D : Derivation k E E) (a b : F) :
    down r D a - b⁻¹ * down r D b =
      r (D (algebraMap F E a) - (algebraMap F E b)⁻¹ * D (algebraMap F E b)) := by
  rw [map_sub, ← map_inv₀, scalar, down_apply, down_apply]

/-- Finite generation internal to the chosen intermediate field. -/
theorem internal (s : Set E) (hs : s.Finite) :
    (⊤ : IntermediateField k (IntermediateField.adjoin k s)).FG := by
  let S := IntermediateField.adjoin k s
  let t := S.val ⁻¹' s
  have ht : t.Finite := hs.preimage S.val.injective.injOn
  let A := IntermediateField.adjoin k t
  have hl : S ≤ A.map S.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    let u : S := ⟨x,IntermediateField.subset_adjoin k s hx⟩
    exact ⟨u,IntermediateField.subset_adjoin k t hx,rfl⟩
  refine IntermediateField.fg_def.mpr ⟨t,ht,top_unique ?_⟩
  intro v _
  obtain ⟨w,hw,h⟩ := hl v.property
  have hv : w = v := Subtype.ext h
  exact hv ▸ hw

end
end Schanuel.ScalarRetraction

#print axioms Schanuel.ScalarRetraction.dual
#print axioms Schanuel.ScalarRetraction.down
#print axioms Schanuel.ScalarRetraction.down_apply
#print axioms Schanuel.ScalarRetraction.scalar
#print axioms Schanuel.ScalarRetraction.retract
#print axioms Schanuel.ScalarRetraction.difference
#print axioms Schanuel.ScalarRetraction.internal

/- Schanuel.ProjectedFieldContradiction -/
/-! The full field-valued final contradiction of Section 8, with the
    geometric input isolated in the projected kernel and moving endpoint
    hypotheses. No assumption of residue existence is used. -/

namespace Schanuel
namespace ProjectedFieldContradiction
noncomputable section
variable {k F I : Type*} [Field k] [Field F] [CharZero F] [Algebra k F]
  [Fintype I]

/-- A projection over the coefficient field, extended to F. -/
def projection {n : ℕ} (P : I → Fin (n+1) → k) :
    (Fin (n+1) → F) →ₗ[F] (I → F) where
  toFun v i := ∑ j, algebraMap k F (P i j) * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The true differential image of the unprojected forms, as a linear map
    on the actual space of field derivations. -/
def evaluation {n : ℕ} (t : F) (z y : Fin n → F) :
    Derivation k F F →ₗ[F] (Fin (n+1) → F) :=
  ResidueImage.evalMap (fun j => UniversalRelations.evalForm (RelativeLaurent.forms (k := k) t z y j))

omit [CharZero F] [Fintype I] in
theorem projection_eval {n : ℕ} (P : I → Fin (n+1) → k)
    (t : F) (z y : Fin n → F) (D : Derivation k F F) (i : I) :
    projection P (evaluation (k := k) t z y D) i =
      UniversalRelations.evalForm (RelativeLaurent.projectedForms P t z y i) D := by
  classical
  change (∑ j, algebraMap k F (P i j) * D.liftKaehlerDifferential (RelativeLaurent.forms (k := k) t z y j)) =
    D.liftKaehlerDifferential (∑ j, algebraMap k F (P i j) • RelativeLaurent.forms (k := k) t z y j)
  simp only [map_sum,map_smul,smul_eq_mul]

/-- In the actual coordinate field, if the projection kernel is in the
    differential image and integral translations are forbidden, no
    derivation annihilating the projected forms can move an endpoint. -/
theorem no_moving_endpoint {n : ℕ} (s : Set F) (hs : s.Finite)
    (hgen : IntermediateField.adjoin k s = ⊤)
    (P : I → Fin (n+1) → k) (t : F) (z y : Fin n → F) (hy : ∀ j, y j ≠ 0)
    (hker : LinearMap.ker (projection (F := F) P) ≤ LinearMap.range (evaluation (k := k) t z y))
    (hno : ∀ (m : Fin n → ℤ), RelativeLaurent.intVector (F := F) m ∈
      LinearMap.range (evaluation (k := k) t z y) → ∀ j, m j = 0)
    (D : Derivation k F F)
    (hD : ∀ i, UniversalRelations.evalForm (RelativeLaurent.projectedForms P t z y i) D = 0)
    (j : Fin n) : D (y j) = 0 := by
  classical
  by_contra hj
  obtain ⟨m,hm,E,hE⟩ := FunctionFieldResidue.projected_residues s hs hgen P t z y hy D hD j hj
  let A := LinearMap.range (evaluation (k := k) t z y)
  have hmem : projection P (RelativeLaurent.intVector (F := F) m) ∈ A.map (projection P) := by
    refine ⟨evaluation (k := k) t z y E,⟨E,rfl⟩,?_⟩
    funext i
    rw [projection_eval]
    exact hE i
  have ha := ProjectedResidues.lift_residue A (projection P) hker _ hmem
  exact hm (hno m ha j)

end
end ProjectedFieldContradiction
end Schanuel

#print axioms Schanuel.ProjectedFieldContradiction.projection
#print axioms Schanuel.ProjectedFieldContradiction.evaluation
#print axioms Schanuel.ProjectedFieldContradiction.projection_eval
#print axioms Schanuel.ProjectedFieldContradiction.no_moving_endpoint

/- Schanuel.AmbientResidues -/
/-! Projected residues in an arbitrary characteristic-zero extension.
Only the subfield generated by the marked coordinates needs the finite
Galois and trace construction. The original derivation need not stabilize
this subfield. -/
namespace Schanuel.AmbientResidues
noncomputable section
open ScalarRetraction ProjectedFieldContradiction RelativeLaurent
set_option maxHeartbeats 1800000
variable {k F E I : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  {n : ℕ} [Fintype I]

theorem at_zero (t : F) (a b : Fin n → F) (D : Derivation k F F) :
    evaluation t a b D 0 = D t := by
  change D.liftKaehlerDifferential (forms t a b 0) = _
  rw [forms, Fin.cons_zero, Derivation.liftKaehlerDifferential_comp_D]

theorem at_succ (t : F) (a b : Fin n → F) (D : Derivation k F F) (i : Fin n) :
    evaluation t a b D i.succ = D (a i) - (b i)⁻¹ * D (b i) := by
  change D.liftKaehlerDifferential (forms t a b i.succ) = _
  simp only [forms, Fin.cons_succ, map_sub, map_smul,
    Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul]

section Tower
variable [Algebra F E] [IsScalarTower k F E]
theorem restricted (t : F) (a b : Fin n → F) (r : E →ₗ[F] F) (D : Derivation k E E)
    (i : Fin (n+1)) :
    evaluation t a b (down r D) i =
    r (evaluation (algebraMap F E t) (algebraMap F E ∘ a) (algebraMap F E ∘ b) D i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [at_zero, at_zero, down_apply]
  · rw [at_succ, at_succ, difference]; rfl

omit [IsScalarTower k F E] in
theorem extended (t : F) (a b : Fin n → F) (D : Derivation k F F) (D' : Derivation k E E)
    (h : ∀ x : F, D' (algebraMap F E x) = algebraMap F E (D x)) (i : Fin (n+1)) :
    evaluation (algebraMap F E t) (algebraMap F E ∘ a) (algebraMap F E ∘ b) D' i =
    algebraMap F E (evaluation t a b D i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [at_zero, at_zero,h]
  · simp only [at_succ, Function.comp_apply,h,map_sub,map_mul,map_inv₀]

theorem tower [CharZero F] [CharZero E] (fg : (⊤ : IntermediateField k F).FG)
    (P : I → Fin (n+1) → k) (t : F) (a b : Fin n → F) (hb : ∀ i, b i ≠ 0)
    (D : Derivation k E E)
    (hD : projection P (evaluation (algebraMap F E t) (algebraMap F E ∘ a)
        (algebraMap F E ∘ b) D) = 0)
    (j : Fin n) (hj : D (algebraMap F E (b j)) ≠ 0) :
    ∃ m : Fin n → ℤ, m j ≠ 0 ∧ ∃ D' : Derivation k E E,
      projection P (evaluation (algebraMap F E t) (algebraMap F E ∘ a)
        (algebraMap F E ∘ b) D') = projection P (intVector m) := by
  obtain ⟨r,hr⟩ := dual F _ hj
  have h : ∀ i, UniversalRelations.evalForm (projectedForms P t a b i) (down r D) = 0 := by
    intro i
    rw [← projection_eval]
    have h' := congrArg r (congrFun hD i)
    simp only [projection,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,
      map_zero,map_sum,IsScalarTower.algebraMap_apply k F E,scalar] at h'
    change ∑ l, algebraMap k F (P i l) * evaluation t a b (down r D) l = 0
    simp_rw [restricted]
    exact h'
  have hm : down r D (b j) ≠ 0 := by rw [down_apply,hr]; exact one_ne_zero
  obtain ⟨s,hs,hg⟩ := IntermediateField.fg_def.mp fg
  obtain ⟨m,hj',d,hd⟩ := FunctionFieldResidue.projected_residues s hs hg P t a b hb _ h j hm
  obtain ⟨D',hD'⟩ := FieldSmooth.extend (E := E) d
  refine ⟨m,hj',D',?_⟩
  funext i
  have hi : projection P (evaluation t a b d) i = projection P (intVector m) i := by
    rw [projection_eval]; exact hd i
  have hv : ∀ l, algebraMap F E (intVector (F := F) m l) = intVector m l := by
    intro l
    refine Fin.cases ?_ (fun s => ?_) l <;> simp [intVector]
  have hi' := congrArg (algebraMap F E) hi
  simp only [projection,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,
    ← IsScalarTower.algebraMap_apply k F E,hv,extended t a b d D' hD'] at hi' ⊢
  exact hi'
end Tower

/-- No finite-generation assumption on the ambient field. -/
theorem projected [CharZero E] (P : I → Fin (n+1) → k)
    (t : E) (a b : Fin n → E) (hb : ∀ i, b i ≠ 0) (D : Derivation k E E)
    (hD : projection P (evaluation t a b D) = 0)
    (j : Fin n) (hj : D (b j) ≠ 0) :
    ∃ m : Fin n → ℤ, m j ≠ 0 ∧ ∃ D' : Derivation k E E,
      projection P (evaluation t a b D') = projection P (intVector m) := by
  let s := insert t (Set.range a ∪ Set.range b)
  have hs : s.Finite := ((Set.finite_range a).union (Set.finite_range b)).insert t
  let S := IntermediateField.adjoin k s
  let t' : S := ⟨t,IntermediateField.subset_adjoin k s (by simp [s])⟩
  let a' (i : Fin n) : S := ⟨a i,IntermediateField.subset_adjoin k s (by simp [s])⟩
  let b' (i : Fin n) : S := ⟨b i,IntermediateField.subset_adjoin k s (by simp [s])⟩
  have hb' : ∀ i, b' i ≠ 0 := fun i h => hb i (congrArg (fun x : S => (x : E)) h)
  exact tower (F := ↥S) (internal s hs) P t' a' b' hb' D hD j hj
end
end Schanuel.AmbientResidues

#print axioms Schanuel.AmbientResidues.at_zero
#print axioms Schanuel.AmbientResidues.at_succ
#print axioms Schanuel.AmbientResidues.restricted
#print axioms Schanuel.AmbientResidues.extended
#print axioms Schanuel.AmbientResidues.tower
#print axioms Schanuel.AmbientResidues.projected

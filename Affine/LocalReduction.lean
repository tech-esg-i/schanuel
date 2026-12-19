module

public import Affine.Transfer
public import OAI.NumberTheory.Transcendence.Exponential.Headline

@[expose] public section

/-! Fill the arithmetic interface using projected residues. No import of
the upstream tangency or reduction proofs is needed. -/
namespace Schanuel.LocalReduction
noncomputable section
open Direction ReuseInputs
open OAI.NumberTheory.Transcendence.Schanuel
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 850000

variable {n : ℕ} {K : IntermediateField ℚ ℂ} {y z : Option (Fin n) → K}
variable (h : Seed K y z)
include h

theorem compatible :
    LinearMap.range (OAI.NumberTheory.Transcendence.Schanuel.disc (K.val ∘ y) (K.val ∘ z)) =
    LinearMap.range (ReuseInputs.disc (K.val ∘ z)) := by
  have he : K.val ∘ y = Complex.exp ∘ (K.val ∘ z) := funext (fun i => (h.exp i).symm)
  rw [he]
  rfl

theorem base_fills (m : Option (Fin n) → ℤ) (h₀ : m none = 0) (hm : m ≠ 0) :
    fills y z m := by
  apply descend (E := ℂ)
  change LinearMap.range (OAI.NumberTheory.Transcendence.Schanuel.disc (K.val ∘ y) (K.val ∘ z)) ⊔
    Submodule.span ℂ {vec ℂ m} = ⊤
  rw [compatible h]
  exact h.image.2.2 m h₀ hm

theorem proper : LinearMap.range (OAI.NumberTheory.Transcendence.Schanuel.disc y z) ≠ ⊤ := by
  intro he
  have hz : fills y z 0 := by unfold fills; rw [he,top_sup_eq]
  have h' := ascend (E := ℂ) _ _ _ hz
  apply h.image.2.1
  rw [← compatible h]
  have h0 : vec ℂ (0 : Option (Fin n) → ℤ) = 0 := by funext i; simp [vec]
  unfold fills at h'
  simp only [h0,Submodule.span_singleton_eq_bot.mpr (rfl : (0 : Option (Fin n) → ℂ) = 0),sup_bot_eq] at h'
  exact h'

/-- The full overfield assertion. In particular F need not be an algebraic
extension, a finitely generated field, or a subfield of the complex numbers. -/
theorem plane {F : Type} [Field F] [CharZero F] (f : K →+* F)
    (D : Derivation ℚ F F) {J : Type} (v : J → Option (Fin n) → F)
    (hc : ∀ j i, D (v j i) = 0)
    (hd : OAI.NumberTheory.Transcendence.Schanuel.disc (f ∘ y) (f ∘ z) D ∈
      Submodule.span F (Set.range v))
    (hm : ∃ i, D (f (y i)) ≠ 0) :
    LinearMap.range (OAI.NumberTheory.Transcendence.Schanuel.disc (f ∘ y) (f ∘ z)) ⊔
      Submodule.span F (Set.range v) = ⊤ := by
  have h₀ : y none = 1 := K.val.injective (by
    rw [map_one]; exact (h.exp none).symm.trans h.image.1)
  have hn (i) : (f ∘ y) i ≠ 0 := by
    apply (map_ne_zero f).mpr
    exact (map_ne_zero K.val).mp (by change (y i : ℂ) ≠ 0; rw [← h.exp]; exact Complex.exp_ne_zero _)
  obtain ⟨i,hi⟩ := hm
  cases i with
  | none => rw [h₀,map_one,D.map_one_eq_zero] at hi; exact (hi rfl).elim
  | some j =>
    obtain ⟨m,hm₀,hmj,hmem⟩ := ConstantPlane.integral (f ∘ y) (f ∘ z)
      (by rw [Function.comp_apply,h₀,map_one]) hn D v hc hd j hi
    let : Algebra K F := f.toAlgebra
    have htop : fills (f ∘ y) (f ∘ z) m :=
      ascend (E := F) y z m (base_fills h m hm₀ (fun he => hmj (congrFun he (some j))))
    apply top_unique
    unfold fills at htop
    rw [← htop]
    exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem ..).mpr hmem)

theorem injective : Function.Injective (OAI.NumberTheory.Transcendence.Schanuel.disc y z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hd
  have hy (i) : D (y i) = 0 := by
    by_contra hm
    have h₁ := plane h (RingHom.id K) D (fun _ : Unit => 0) (by simp)
      (by change OAI.NumberTheory.Transcendence.Schanuel.disc y z D ∈ _; rw [hd]; exact zero_mem _)
      ⟨i,hm⟩
    apply proper h
    simpa [Function.comp_def] using h₁
  apply ResidueIntegration.derivation_zero_of_generators D _ h.generates
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact hy i
  · have h₁ := congrFun hd i
    simpa only [disc_apply,hy,zero_div,sub_zero,Pi.zero_apply] using h₁

theorem dimension :
    Module.finrank K (Derivation ℚ K K) = Fintype.card (Fin n) := by
  let d := OAI.NumberTheory.Transcendence.Schanuel.disc y z
  have hr : Module.finrank K (LinearMap.range d) < n+1 := by
    have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (proper h))
    simpa [finrank_top,Module.finrank_pi,Fintype.card_option] using ht
  have he : n ≤ Module.finrank K (LinearMap.range d) := by
    by_cases hn : n = 0
    · exact hn.le.trans (Nat.zero_le _)
    let j : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    let m : Option (Fin n) → ℤ := Pi.single (some j) (1 : ℤ)
    have hm : m ≠ 0 := fun e => (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [m] using congrFun e (some j))
    have hf := base_fills h m (by simp [m]) hm
    have hv : vec K m ≠ 0 := fun e => (one_ne_zero : (1 : K) ≠ 0) (by simpa [vec,m] using congrFun e (some j))
    have hle := Submodule.finrank_add_le_finrank_add_finrank
      (LinearMap.range d) (Submodule.span K {vec K m})
    change LinearMap.range d ⊔ Submodule.span K {vec K m} = ⊤ at hf
    rw [hf,finrank_top,Module.finrank_pi,Fintype.card_option,Fintype.card_fin,
      finrank_span_singleton hv] at hle
    omega
  rw [← LinearMap.finrank_range_of_inj (injective h), Fintype.card_fin]
  exact Nat.le_antisymm (Nat.le_of_lt_succ hr) he

theorem counterexample : Counterexample y z K.val.toRingHom where
  tau := h.period
  exp := h.exp
  li := h.independent
  mov := h.moves
  generated := h.generates
  trdeg := h.rank
  finite_der := Module.Finite.of_injective _ (injective h)
  finrank_der := dimension h
  disc_injective := injective h
  ax := fun f => plane h f

omit h in
theorem exclusion (hn : NoCounterexample) : ReuseInputs.exclude :=
  fun n K y z seed => hn (Fin n) K y z (counterexample seed)

omit h in
theorem both (hl : OAI.NumberTheory.Transcendence.Exponential.LogAI.{0}) (hn : NoCounterexample) :
    SchanuelStatement ∧ DifferentialStatement :=
  ⟨ReuseReduction.schanuel hl (exclusion hn),ReuseReduction.differential hl (exclusion hn)⟩

end
end Schanuel.LocalReduction

#print axioms Schanuel.LocalReduction.compatible
#print axioms Schanuel.LocalReduction.base_fills
#print axioms Schanuel.LocalReduction.proper
#print axioms Schanuel.LocalReduction.plane
#print axioms Schanuel.LocalReduction.injective
#print axioms Schanuel.LocalReduction.dimension
#print axioms Schanuel.LocalReduction.counterexample
#print axioms Schanuel.LocalReduction.exclusion
#print axioms Schanuel.LocalReduction.both

module
public import Affine.AnalyticJets

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Schanuel.JetBound
open PolyAction Matrix HolRing Filter Topology Module
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

open OAI.NumberTheory.Transcendence.Schanuel Groups MovingFlags
variable {B I K : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] {b : B → K} {c : E B} (g : K →+* HolOs c)

/-- Scalar derivative test, with the polynomial represented by its
linear functional on the monomial column. Padding permits all orders ≤ l. -/
def vanishes (y z : I → K) (t : K) (D l : ℕ) (p : E B)
    (f : Dual ℂ (Mon I D → ℂ)) :=
  ∀ w : Word B l, iterate (fun j => diff j)
    (fun q => f (evalVec D (normalized g y z t p q))) w p = 0

omit [Fintype B] in
theorem unit_partials (f : E B → Unit → ℂ) {l : ℕ} (w : Word B l) (p : E B) :
    partials f w p () = iterate (fun j => diff j) (fun q => f q ()) w p := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih =>
    specialize ih (Fin.tail w)
    unfold partials at *
    simp only [iterate]
    cases w 0 with
    | none => exact ih p
    | some j => exact congrArg (fun k => diff j k p) (funext ih)

variable (hb : IsTranscendenceBasis ℚ b) (base : ∀ i, g (b i) = HolOs.coord c i)
    (δ : B → Derivation ℚ K K) (unit : ∀ i j, δ i (b j) = if i=j then 1 else 0)
    (y z : I → K) (ny : ∀ i, y i ≠ 0) (t : K) (nt : t ≠ 0)
include hb base unit ny

theorem postcompose {H : Type} (D : ℕ) {l : ℕ} (w : Word B l) :
    ∀ᶠ p in 𝓝 c, ∀ M : Matrix H (Mon I D) ℂ,
      partials (fun q => M *ᵥ evalVec D (normalized g y z t p q)) w p =
        M *ᵥ partials (fun q => evalVec D (normalized g y z t p q)) w p := by
  filter_upwards [translated_words (H:=H) g hb base δ unit y z ny D w,
    translated_words (H:=Mon I D) g hb base δ unit y z ny D w] with p left right M
  let N := undo D (ev g p t) (ev g p ∘ z)
  have h₁ := (left (M*N)).self_of_nhds
  have h₂ := (right N).self_of_nhds
  simp only [← mulVec_mulVec,N,normalize] at h₁ h₂
  rw [h₁,h₂]

theorem row_order (D l : ℕ) :
    ∀ᶠ p in 𝓝 c, ∀ f : Dual ℂ (Mon I D → ℂ), (∀ v ∈ jets g y z t D l p, f v = 0) ↔ vanishes g y z t D l p f := by
  filter_upwards [eventually_all.mpr fun w : Word B l =>
    postcompose (H:=Unit) g hb base δ unit y z ny t D w] with p h f
  let F : (Mon I D → ℂ) →ₗ[ℂ] Unit → ℂ := LinearMap.pi fun _ => f
  have pair (w : Word B l) : iterate (fun j => diff j)
      (fun q => f (evalVec D (normalized g y z t p q))) w p =
      f (partials (fun q => evalVec D (normalized g y z t p q)) w p) := by
    have e := congrFun (h w F.toMatrix') ()
    simp only [LinearMap.toMatrix'_mulVec,unit_partials] at e
    exact e
  constructor
  · intro hv w
    rw [pair]
    exact hv _ (Submodule.subset_span ⟨w,rfl⟩)
  · intro hv
    have le : jets g y z t D l p ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      exact (pair w).symm.trans (hv w)
    exact fun _ hx => le hx

end Schanuel.Base

#print axioms Schanuel.Base.vanishes
#print axioms Schanuel.Base.unit_partials
#print axioms Schanuel.Base.postcompose
#print axioms Schanuel.Base.row_order

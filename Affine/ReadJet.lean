module
public import Affine.KernelTransport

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

def ev (p : E B) (x : K) := (g x).rep p
abbrev germ (c : E B) := (Germ.coeRingHom (𝓝 c) : (E B → ℂ) →+* Germ (𝓝 c) ℂ)

omit [CharZero K] [Fintype B] [DecidableEq B] in
theorem read_inv (a : K) (nz : a ≠ 0) :
    ∀ᶠ p in 𝓝 c, ev g p a ≠ 0 ∧ ev g p (a⁻¹) = (ev g p a)⁻¹ := by
  have m : ∀ᶠ p in 𝓝 c, ev g p a * ev g p (a⁻¹) = 1 :=
    Germ.coe_eq.mp (show realize g a * realize g (a⁻¹) = 1 by
      rw [← map_mul,mul_inv_cancel₀ nz,map_one])
  filter_upwards [m] with p hp
  exact ⟨left_ne_zero_of_mul_eq_one hp,(inv_eq_of_mul_eq_one_right hp).symm⟩

omit [CharZero K] [Fintype B] [DecidableEq B] [DecidableEq I] in
theorem read_mul {J : Type} [Fintype J] (A : Matrix I J K) (v : J → K) :
    ∀ᶠ p in 𝓝 c, ev g p ∘ (A *ᵥ v) = A.map (ev g p) *ᵥ (ev g p ∘ v) := by
  have eq (i : I) : realize g ((A *ᵥ v) i) =
      germ c (fun p => (A.map (ev g p) *ᵥ (ev g p ∘ v)) i) := by
    rw [RingHom.map_mulVec,mulVec,dotProduct]
    have e : (fun p => (A.map (ev g p) *ᵥ (ev g p ∘ v)) i) =
        ∑ j, (fun p => ev g p (A i j)) * (fun p => ev g p (v j)) := by
      funext p; simp [mulVec,dotProduct]
    rw [e,map_sum]
    rfl
  exact (eventually_all.mpr fun i => Germ.coe_eq.mp (eq i)).mono fun _ h => funext h

omit [CharZero K] [Fintype B] [DecidableEq B] [DecidableEq I] in
theorem read_eval (D : ℕ) (z : I → K) :
    ∀ᶠ p in 𝓝 c, ev g p ∘ evalVec D z = evalVec D (ev g p ∘ z) := by
  have eq (m : Mon I D) : realize g (evalVec D z m) =
      germ c (fun p => evalVec D (ev g p ∘ z) m) := by
    have e : (fun p => evalVec D (ev g p ∘ z) m) =
        ∏ i, (fun p => ev g p (z i)) ^ m.val i := by
      funext p; simp [evalVec_eq,monoEval_prod]
    rw [e]
    simp only [evalVec_eq,monoEval_prod,map_prod,map_pow]
    rfl
  exact (eventually_all.mpr fun m => Germ.coe_eq.mp (eq m)).mono fun _ h => funext h

omit [Fintype B] [DecidableEq B] [DecidableEq I] in
theorem read_step {D : ℕ} (v : Mon I D → K) (δ : Derivation ℚ K K) (y : I → K) :
    ∀ᶠ p in 𝓝 c, ev g p ∘ nabla δ y v =
      ev g p ∘ δ ∘ v - raiseL (ev g p ∘ dlog y δ) (ev g p ∘ v) := by
  have eq (m : Mon I D) : realize g (nabla δ y v m) =
      germ c (fun p => ev g p (δ (v m)) -
        raiseL (ev g p ∘ dlog y δ) (ev g p ∘ v) m) := by
    let a := dlog y δ
    have e : (fun p => ev g p (δ (v m)) -
        raiseL (ev g p ∘ dlog y δ) (ev g p ∘ v) m) =
        (fun p => ev g p (δ (v m))) -
        ∑ i, (fun p => ev g p (a i)) * ((m.val i : E B → ℂ) *
          (fun p => ev g p (v (lower m i)))) := by
      funext p; simp [raiseL_apply,a]
    rw [e]
    simp only [nabla_apply,map_sub,map_sum,map_mul,map_natCast]
    rfl
  exact (eventually_all.mpr fun m => Germ.coe_eq.mp (eq m)).mono fun _ h => funext h

theorem norm_map {R T : Type} [CommRing R] [CommRing T] (D : ℕ)
    (a : R) (v : I → R) (f : R →+* T) :
    (affMat D (a • (1 : Matrix I I R)) (-(a • v))).map f =
      affMat D (f a • (1 : Matrix I I T)) (-(f a • (f ∘ v))) := by
  rw [map_affMat,show (a • (1 : Matrix I I R)).map f = f a • 1 by
    ext; simp [Matrix.one_apply,apply_ite f]]
  congr 1
  funext i
  simp

omit [CharZero K] [Fintype B] [DecidableEq B] in
theorem read_undo (D : ℕ) (t : K) (nz : t ≠ 0) (z : I → K) :
    ∀ᶠ p in 𝓝 c, (undo D t z).map (ev g p) = undo D (ev g p t) (ev g p ∘ z) := by
  let a : E B → ℂ := fun p => ev g p (t⁻¹)
  let v := fun i p => ev g p (z i)
  let M := affMat D (a • (1 : Matrix I I (E B → ℂ))) (-(a • v))
  have e : (undo D t z).map (realize g) = M.map (germ c) := by
    rw [undo,norm_map,norm_map]
    rfl
  have h : ∀ᶠ p in 𝓝 c, ∀ i j, ev g p (undo D t z i j) = M i j p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Germ.coe_eq.mp (congrArg (fun A => A i j) e)
  filter_upwards [h,read_inv g t nz] with p hp inv
  have f : (undo D t z).map (ev g p) = M.map (Pi.evalRingHom _ p) := Matrix.ext hp
  rw [f]
  have ea : Pi.evalRingHom (fun _ : E B => ℂ) p a = (ev g p t)⁻¹ := inv.2
  rw [norm_map,ea,undo]
  rfl

end Schanuel.Base

#print axioms Schanuel.Base.ev
#print axioms Schanuel.Base.germ
#print axioms Schanuel.Base.read_inv
#print axioms Schanuel.Base.read_mul
#print axioms Schanuel.Base.read_eval
#print axioms Schanuel.Base.read_step
#print axioms Schanuel.Base.norm_map
#print axioms Schanuel.Base.read_undo

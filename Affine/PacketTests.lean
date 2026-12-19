module
public import Affine.ConnectedRanks
public import OAI.NumberTheory.Transcendence.Schanuel.Approximation.Construction
/-! Fixed coefficient expressions in the original coordinates. The
choice is made once, before taking any sequence or refinement. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000
open Filter Module Places Approximation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}

local notation "U₀" => hyperfilter ℕ

def Formula (s : Set K) (x : K) (g : (K → ℂ) → ℂ) : Prop :=
  ∀ (f : K →+* UltraGerm U₀ ℂ) (a : ℕ → K → ℂ),
    (∀ b ∈ s, f b = seqGerm U₀ (fun i => a i b)) →
    f x = seqGerm U₀ (fun i => g (a i))

inductive Regular (s : Set K) : K → ((K → ℂ) → ℂ) → Prop
  | input (a : K) (h : a ∈ s) : Regular s a (fun u => u a)
  | rat (q : ℚ) : Regular s (q:K) (fun _ => (q:ℂ))
  | add {a b f g} : Regular s a f → Regular s b g → Regular s (a+b) (fun u => f u + g u)
  | mul {a b f g} : Regular s a f → Regular s b g → Regular s (a*b) (fun u => f u * g u)
  | inv {a f} : a ≠ 0 → Regular s a f → Regular s a⁻¹ (fun u => (f u)⁻¹)

theorem regular_exists (s : Set K) (gen : IntermediateField.adjoin ℚ s = ⊤) (x : K) :
    ∃ g, Regular s x g := by
  have hx : x ∈ IntermediateField.adjoin ℚ s := by rw [gen]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨_,.input x hx⟩
  | algebraMap q => exact ⟨_,.rat q⟩
  | add x y _ _ ih jh => exact ⟨_,.add ih.choose_spec jh.choose_spec⟩
  | mul x y _ _ ih jh => exact ⟨_,.mul ih.choose_spec jh.choose_spec⟩
  | inv x _ ih =>
    by_cases z : x = 0
    · exact ⟨_,by simpa [z] using Regular.rat (s:=s) 0⟩
    · exact ⟨_,.inv z ih.choose_spec⟩

variable {s : Set K} {x : K} {f : (K → ℂ) → ℂ}

theorem Regular.formula (e : Regular s x f) : Formula s x f := by
  intro φ a hm
  induction e with
  | input x hx => exact hm x hx
  | rat q =>
    change φ (q:K) = constGerm (hyperfilter ℕ) (q:ℂ)
    rw [map_ratCast,map_ratCast]
  | add _ _ ih jh => rw [map_add,ih,jh]; rfl
  | mul _ _ ih jh => rw [map_mul,ih,jh]; rfl
  | inv _ _ ih => rw [map_inv₀,ih]; rfl

abbrev Reader (K : IntermediateField ℚ ℂ) := K → (K → ℂ) → ℂ

def Reads (y z : Option ι → K) (g : Reader K) : Prop :=
  ∀ x, Regular (Set.range y ∪ Set.range z) x (g x)

omit [DecidableEq ι] in
theorem reader_exists (adv : Counterexample y z K.val.toRingHom) : ∃ g, Reads y z g :=
  Classical.axiomOfChoice (regular_exists _ adv.generated)

def daily (C : PacketSequence good y z i₀) (g : Reader K) (A : Test ι K D) (t : ℕ) (σ : Arch) :=
  (A.map (fun x => σ (g x (C.day t).sample))) *
    ((momentMap D ((C.day t).p : ℤ) (C.day t).W).map (Int.castRingHom ℂ))

def reindex (C : PacketSequence good y z i₀) (v : ℕ → ℕ) (le : ∀ i, i ≤ v i) :
    PacketSequence good y z i₀ where
  J := C.J
  η := C.η
  margin := C.margin
  c := C.c ∘ v
  cheap := C.cheap.comp (tendsto_atTop_mono le tendsto_id)
  day i := C.day (v i)
  grows i := (le i).trans (C.grows _)

omit [DecidableEq ι] in
theorem read_back (C : PacketSequence good y z i₀) {g : Reader K} (hg : Reads y z g)
    (P : ApproxData (Pivots C.J) y z U₀) (v : ℕ → ℕ)
    (data : ∀ i, P.p i = (C.day (v i)).p ∧ P.W i = (C.day (v i)).W ∧
      ∀ a ∈ Set.range y ∪ Set.range z, P.eval a i = (C.day (v i)).sample a)
    (A : ℕ → Test ι K D) (n : ℕ) :
    ∀ᶠ i in U₀, ∀ l < n, ∀ σ : Arch, daily C g (A l) (v i) σ = evaluation P (A l) i σ := by
  let f := P.M.subtype.comp P.lift
  have inputs (a : K) (ha : a ∈ Set.range y ∪ Set.range z) :
      f a = seqGerm U₀ (fun i => (C.day (v i)).sample a) :=
    (P.lift_eq a).trans (Germ.coe_eq.mpr (.of_forall fun i => (data i).2.2 a ha))
  have value (a : K) : ∀ᶠ i in U₀, g a (C.day (v i)).sample = P.eval a i :=
    Germ.coe_eq.mp (((hg a).formula f (fun i => (C.day (v i)).sample) inputs).symm.trans (P.lift_eq a))
  have ev : ∀ᶠ i in U₀, ∀ l ∈ Finset.range n, ∀ a b,
      g (A l a b) (C.day (v i)).sample = P.eval (A l a b) i :=
    (eventually_all_finset _).mpr fun l _ => eventually_all.mpr fun a =>
      eventually_all.mpr fun b => value _
  filter_upwards [ev] with i hi
  intro l hl σ
  unfold daily evaluation packetMap
  rw [(data i).1,(data i).2.1]
  congr 1
  ext a b
  rw [Matrix.map_apply,Matrix.map_apply,hi l (Finset.mem_range.mpr hl)]

end Schanuel.Sheet

#print axioms Schanuel.Sheet.Formula
#print axioms Schanuel.Sheet.Regular
#print axioms Schanuel.Sheet.regular_exists
#print axioms Schanuel.Sheet.Regular.formula
#print axioms Schanuel.Sheet.Reader
#print axioms Schanuel.Sheet.Reads
#print axioms Schanuel.Sheet.reader_exists
#print axioms Schanuel.Sheet.daily
#print axioms Schanuel.Sheet.reindex
#print axioms Schanuel.Sheet.read_back

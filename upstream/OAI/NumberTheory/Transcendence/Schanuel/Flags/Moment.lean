/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Quotient
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Transport
public import OAI.NumberTheory.Transcendence.Groups.VecSpan

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Matrix PolyAction

variable {p : Pole} {ι : Type}

/-- Unit sources. -/
abbrev site (t : ι → Dot p) : Holonomy.Site p ι := stem t

/-- Unit sources and auxiliary units. -/
abbrev bigSite (m : ℕ) (t : ι → Dot p) : Holonomy.Site p (Slots ι m) :=
  stem (Sum.elim t 1)

variable {K : IntermediateField ℚ ℂ}
variable [Fintype ι] [DecidableEq ι]

/-- Use the same logarithmic coordinate frame on the ambient space
and on the pivot coordinates. -/
def logFrame (b d : ℕ) (w : ι → ℂ) : Frame (Mon ι d) ℂ where
  degree i := b + i.val.degree
  basis := (tatePeriodUnit ^ b • AGL.sym d ⟨tatePeriodUnit • 1, w⟩)⁻¹

lemma logFrame_coor (b d : ℕ) (w : ι → ℂ) :
    (logFrame b d w).coor = tatePeriod ^ b • affMat d (tatePeriod • 1) w := rfl

lemma logFrame_weighs (b d : ℕ) (w : ι → ℂ) : (logFrame b d w).SplitsWeights := by
  have hw : PreservesWeights (logFrame b d w).degree (logFrame b d w).degree
      (logFrame b d w).coor := by
    rw [logFrame_coor]
    apply ShiftGE.smul
    intro i j hij
    dsimp only [logFrame] at hij
    by_contra h
    have := degree_le_of_affMat h
    omega
  exact hw.inv

/-- The moving degree flags on paths, in flat coordinates
(direct sum over `D`). -/
def seed {D : Type} [Fintype D] [DecidableEq D]
    (n : ℕ) (s : Holonomy.Site p ι) (c : D → Coord ι → K) :
    Arc (Ix n ι × D) where
  degree i := deg i.1
  basis z := (glBlockDiagonal fun d =>
    cmp n (s.ray (algebraMap K ℂ ∘ c d) z))⁻¹

/-- Frames and arrows of the diagram. Use `Generated` for the properties. -/
structure Diagram (ι : Type) [Fintype ι] [DecidableEq ι]
    (n m d : ℕ) where
  D : Type
  I : Type
  J : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [neD : Nonempty D]
  [finI : Fintype I]
  [decI : DecidableEq I]
  [neI : Nonempty I]
  [finJ : Fintype J]
  [decJ : DecidableEq J]
  [neJ : Nonempty J]
  F₀ : Arc (Big n ι m × D)
  F₁ : Arc I
  F₂ : Arc J
  F₃ : Frame (Mon ι d) ℂ
  G₀ : Frame (Big n ι m × D) ℂ
  G₁ : Frame I ℂ
  G₂ : Frame J ℂ
  G₃ : Frame (Mon ι d) ℂ
  X : Matrix I (Big n ι m × D) ℤ
  Y : Matrix I J ℤ
  Z : Matrix (Mon ι d) J ℤ

attribute [instance] Diagram.finD Diagram.decD Diagram.neD Diagram.finI Diagram.decI
  Diagram.neI Diagram.finJ Diagram.decJ Diagram.neJ

variable {n m d : ℕ}

/-- Intertwining squares connecting the seed and final representations. -/
def Diagram.Links (P : Diagram ι n m d)
    {R : Type} [CommRing R]
    (A : GL (Big n ι m) R)
    (B : Matrix (Mon ι d) (Mon ι d) R) : Prop :=
  ∃ U : GL P.I R, ∃ V : GL P.J R,
    U.val * P.X.map (Int.castRingHom R) =
      P.X.map (Int.castRingHom R) * blockDiagonal (fun _ => A.val) ∧
    U.val * P.Y.map (Int.castRingHom R) =
      P.Y.map (Int.castRingHom R) * V.val ∧
    B * P.Z.map (Int.castRingHom R) =
      P.Z.map (Int.castRingHom R) * V.val

/-- The squares exist whenever the seed actions come from tensor
products with the expected shape on the auxiliary slots, and the
final action is obtained by moment projection and Tate twist. -/
def Diagram.Arithmetic (P : Diagram ι n m d) : Prop :=
  ∀ (hn : 1 ≤ n) (hd : d ≤ n) {R : Type} [CommRing R]
    (x : Rˣ) (f : Slots ι m → GL (W n) R)
    (B : Matrix (Mon ι d) (Mon ι d) R),
    (∀ i, GradedScaling len (x : R) (f i).val) →
    (∀ r, (f (.inr r)).val (short hn) emptyW = 0) →
    B * (bettiMoment ι hd).map (Int.castRingHom R) =
      (bettiMoment ι hd).map (Int.castRingHom R) * (tensorFamily (fun i => f (.inl i))).val →
    P.Links (tensorFamily f) ((x : R) ^ (m+1) • B)

/-- Analytic conditions on pp diagram. -/
structure Sound (P : Diagram ι n m d) : Prop where
  trans₀ : P.F₀.Transverse
  trans₁ : P.F₁.Transverse
  trans₂ : P.F₂.Transverse
  activeX : P.F₀.Surj P.F₁ (P.X.map (Int.castRingHom ℂ))
  activeY : P.F₂.Inj P.F₁ (P.Y.map (Int.castRingHom ℂ))
  activeZ : (P.F₂.atPt 0).Surj P.F₃ (P.Z.map (Int.castRingHom ℂ))
  weight₀ : P.G₀.SplitsWeights
  weight₁ : P.G₁.SplitsWeights
  weight₂ : P.G₂.SplitsWeights
  weight₃ : P.G₃.SplitsWeights
  centralX : P.G₀.Central P.G₁ (P.X.map (Int.castRingHom ℂ))
  centralY : P.G₂.Central P.G₁ (P.Y.map (Int.castRingHom ℂ))
  centralZ : P.G₂.Central P.G₃ (P.Z.map (Int.castRingHom ℂ))

structure Generated (y z : ι → K) (t : ι → Dot p)
    (P : Diagram ι n m d) : Prop extends Sound P where
  arithmetic : P.Arithmetic
  seeded : ∃ c : P.D → Coord (Slots ι m) → K,
    P.F₀ = seed n (bigSite m t) c
  center : P.G₀ = P.F₀.atPt 0
  frame : P.G₃ = logFrame (m+1) d (algebraMap K ℂ ∘ z)
  top : P.F₃.Mem 0 (evalVec d 0)
  contain : ∀ l, l ≤ m → ∀ v, P.F₃.Mem l v →
    affMat d (tatePeriod • 1) (algebraMap K ℂ ∘ z) *ᵥ v ∈
      Groups.vecSpan (algebraMap K ℂ) (JetBound.jet d y z l)

/-- Generation of Kummer moment flags from free path seed arcs. -/
class Generation : Prop where
  produce {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} (tr : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (y z : ι → K) {p : Pole} (t : ι → Dot p)
    (hy : ∀ i, (t i).z = y i)
    (hz : ∀ i, (t i).log = z i)
    {n m d : ℕ} (lt : m < n) (le : d ≤ n) :
    ∃ P : Diagram ι n m d, Generated y z t P

end OAI.NumberTheory.Transcendence.Schanuel.Flags

/- Modified from OpenAI, openai/math. Restrict the boundary query to the selected transports. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.DirectSum
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.GaloisAction

/-!
# Specialization of the moment diagram

Choose permutations of the initial labels that stabilize along the inner ultrafilter. The
sampled vertices then satisfy the boundary condition. Holding the dormant frame fixed,
transfer the relation through the path diagram to the moment frame. A single field
automorphism for each sample and index determines the required transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Places MomentPacking PolyAction ArithmeticPlane Kummer Flags PathTransport Variation Filter

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}

abbrev plan (P : ApproxData J y z U) (a : Set.Ioo (0:ℝ) (P.η/2)) (d : ℕ) : Plan where
  U := U
  k := P.k
  k_large := P.k_large
  k_grows := P.k_grows
  η := P.η
  margin := P.margin
  a := a
  reserve := a.property
  μ := P.μ
  P := Mon J d
  packet n v := P.packet n (samplePoints J d v)
  mass n v := P.mass n (samplePoints J d v)

namespace PathDiagram

variable [StateSpace.Facts] {d m : ℕ} {δ : ℝ} (e : PathDiagram y z d m)

section generic

variable {p : Plan} (s : MeasurementSystem p e.N δ)
variable (A : s.Transport (Big e.n (Option ι) m))
variable (B : s.Transport (Mon (Option ι) d))

/-- Display only the initial vertex indexed by j, using the one specified action. -/
abbrev AtVertex (j : e.g.D) : Prop :=
  s.pp.boundary.Related (s.wire _) (fun x => s.display x.1 A (s.sight (e.target j) e.n x.2))

/-- Freeze the dormant flag for the given boundary display. -/
private lemma begin_solo (j : e.g.D) (he : e.AtVertex s A j) :
    s.Early A ((e.solo j).atPt 0) (e.solo j) := by
  unfold MeasurementSystem.Early MeasurementSystem.Eligible
  refine (congrArg (s.pp.boundary.Related _) (funext fun x => ?_)).mp he
  exact s.stable x.1 <| (e.ready j).freeze (e.solo_weighs j) (s.m x.1).midscale
    (s.punct x).tends (s.low x)

/-- Move through the diagram, using intertwining squares. -/
private lemma through (hs : ∀ j, e.AtVertex s A j)
    (hl : ∀ v, ∀ᶠ i in s.f.V, e.g.Links (A v i) (B v i).val) :
    s.Late B e.g.G₃ e.g.F₃ := by
  let T₀ := s.stack (D := e.g.D) (fun _ => A)
  obtain ⟨T₁, T₂, hX, hY, hZ⟩ :
      ∃ T₁ T₂, s.Compatible T₀ T₁ e.g.X ∧
        s.Compatible T₂ T₁ e.g.Y ∧ s.Compatible T₂ B e.g.Z := by
    unfold Flags.Diagram.Links at hl
    choose T₁ h using (fun v => (hl v).choice)
    choose T₂ h using (fun v => (h v).choice)
    exact ⟨T₁, T₂,
      fun v => (h v).mono fun _ hi => hi.1,
      fun v => (h v).mono fun _ hi => hi.2.1,
      fun v => (h v).mono fun _ hi => hi.2.2⟩
  have h₀ : s.Early T₀ e.g.G₀ e.g.F₀ :=
    s.early_stack e.r₀ e.pieces₀ e.pieces fun j => e.begin_solo s A j (hs j)
  have h₁ := s.early_push hX e.r₀ e.r₁ e.gen.centralX e.gen.activeX h₀
  have h₂ := s.early_pull hY e.r₂ e.r₁ e.gen.centralY e.gen.activeY h₁
  have h₂' := s.specialize_arc e.r₂ e.gen.trans₂ h₂
  exact s.late_push hZ e.r₂.toSetUp e.r₃ e.gen.centralZ e.gen.activeZ h₂'

end generic

/- The packet index c is independent of the degree d of the path diagram. -/
variable {c : ℕ}
variable (P : ApproxData J y z U) (a : Set.Ioo (0:ℝ) (P.η/2))
  (s : MeasurementSystem (plan P a c) e.N δ)

abbrev seedTransport (σ : Mon J c → s.f.I → Arch) :
    s.Transport (Big e.n (Option ι) m) :=
  fun v i => e.route P (s.f.n i) (σ v i)

abbrev momentTransport (σ : Mon J c → s.f.I → Arch) :
    s.Transport (Mon (Option ι) d) :=
  fun v i => MomentPacking.momentTransport d (χ (σ v i)) ((χ (σ v i)) ^ (m+1)) (P.b (s.f.n i) (σ v i))

private def stamp (i : s.f.I) (σ : Arch) :=
  ComplexDigits.pDual (s.b (s.f.n i)) (e.route P (s.f.n i) σ)

omit [StateSpace.Facts] in
private lemma settle {X : Type} [Finite X] (a : ℕ → X) :
    ∃ k, ∀ᶠ b in cloud, a b = a k := by
  obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ b in cloud, ∃ x, a b = x from .of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨k, hk⟩ := hx.exists
  exact ⟨k, hx.mono fun _ h => h.trans hk.symm⟩

private lemma seeded (σ : Mon J c → s.f.I → Arch)
    (h : ∀ v i, ∀ᶠ b in cloud, e.stamp P a s i (s.f.σ i v b) = e.stamp P a s i (σ v i))
    (j : e.g.D) :
    Seed s.f e.n s.b (e.target j) (s.twist (e.seedTransport P a s σ)) := by
  refine ⟨fun n => e.trial P j n 1,
    fun i v b => e.trial P j (s.f.n i) (s.f.σ i v b), ?_⟩
  constructor
  · exact e.trial_height P j _ (plan P a c).padding_pos
  · intro v
    refine tendsto_def.mpr fun w hw => ?_
    change ∀ᶠ i in s.f.V, ∀ᶠ b in cloud, e.trial P j (s.f.n i) (s.f.σ i v b) ∈ w
    exact (s.f.eventually (e.trial_eventually P j hw)).mono fun i hi =>
      .of_forall fun b => hi _ _ (s.f.mem i v b)
  · intro v c _
    exact (s.f.eventually (e.trial_close P j c)).mono fun i hi =>
      .of_forall fun b => hi _ _ (s.f.mem i v b)
  · intro v
    exact (s.f.eventually (e.trial_rel P j)).mono fun i hi =>
      (h v i).mono fun b hb => ⟨P.fixes (s.f.mem i v b), hi _ _ (s.f.mem i v b), hb⟩

/-- Fix the packet representatives before requesting any boundary displays.
One transport and the vertices of this diagram suffice. -/
lemma execute_selected [Curves.ProGalois] :
    ∃ σ : Mon J c → s.f.I → Arch,
      (∀ v i, σ v i ∈ P.packet (s.f.n i) (samplePoints J c v)) ∧
      (∀ j, Seed s.f e.n s.b (e.target j) (s.twist (e.seedTransport P a s σ))) ∧
      ((∀ j, e.AtVertex s (e.seedTransport P a s σ) j) →
        s.Late (e.momentTransport P a s σ) e.g.G₃ e.g.F₃) := by
  choose k hk using (fun v i => settle (fun b => e.stamp P a s i (s.f.σ i v b)))
  let σ v i := s.f.σ i v (k v i)
  have h v i : σ v i ∈ P.packet (s.f.n i) (samplePoints J c v) := s.f.mem _ _ _
  refine ⟨σ, h, e.seeded P a s σ hk, fun shown =>
    e.through s (e.seedTransport P a s σ) _ shown ?_⟩
  exact fun v => (s.f.eventually (e.links P)).mono fun i hi => hi _ _ (h v i)

lemma execute [Curves.ProGalois] (hs : s.Prime) :
    ∃ σ : Mon J c → s.f.I → Arch,
      (∀ v i, σ v i ∈ P.packet (s.f.n i) (samplePoints J c v)) ∧
      s.Late (e.momentTransport P a s σ) e.g.G₃ e.g.F₃ := by
  obtain ⟨σ, mem, seeds, finish⟩ := e.execute_selected P a s
  exact ⟨σ, mem, finish (fun j =>
    hs (e.target j) e.n e.deg_le (e.seedTransport P a s σ) (seeds j))⟩

end PathDiagram

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

/- Modified from OpenAI, openai/math. A selected diagram with a simultaneous readout. See upstream/ORIGIN.md. -/
module

public import Affine.TerminalCount
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Boundary
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Measurements
public import OAI.NumberTheory.Transcendence.Schanuel.GridData.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Existence
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.SiteStates
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Sampling
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Simultaneous

/-!
# Existence of a measurement system

Calibration and active filtrations give simultaneous measurements at a common exponent. Path
calibration gives the boundary relation for each admissible initial profile. Inverting the
block permutations returns the measurements to the reference coordinates. See §§M4 and K of
the Schanuel manuscript.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Pairing MovingFlags

section
variable [StateSpace.Facts] {p : Plan} {f : SelectedScales p} {E : StateFamily f}
variable {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}

omit [StateSpace.Facts] in
private lemma relay [TransmissionLaw] (E : StateFamily f) :
    ∃ B A, Nonempty (Calibration.Relay f E B A) := by
  choose B A h using fun i v => TransmissionLaw.exists_tr (E i v) (p.pattern (f.n i))
  exact ⟨B, A, ⟨fun i v => (h i v).some⟩⟩

variable [∀ i v, (E i v).Kit]

private lemma signals (grid : GridData.FiltrationExists) (T : Calibration.Relay f E B A)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (v : p.P) :
    Nonempty (ActiveFiltration (mantle f A v) β ((1 - β)/2)) :=
  grid _ (mantle_shallow f A v)
    (fun i => ⟨⟨ℕ, p.sky _, rfl, E i v, inferInstance, p.pattern _, rfl, B i v, T i v⟩⟩)
    β hβ.1 hβ.2

open PathTransport Circuit Holonomy DiskDiagram
variable [Recenter.Laws]
variable {T : Calibration.Relay f E B A}
variable {w : Waist p} {H : ClosedPairs f w E}
variable (M : Medium f w E H B A T)
variable {N R : ℕ} {δ : ℝ}
variable (F : ∀ v, Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ)

private abbrev prepared : MeasurementSystem p N δ :=
  ⟨f, A, R, w, F, M.toSampleRelation⟩

/-- Synchronize once, before looking up any individual vertex. All the
vertices use the same transport, degree, pole, index type and measurement. -/
private lemma read_family [Swap.RecoveryCriterion] [PathCalibration.Calibration]
    [PathProfiles.Synchronization] {P : Pole} {I : Type} [Fintype I] [DecidableEq I]
    (d : ℕ) (hd : ∀ j : Ix d I, deg j ≤ N)
    (U : (prepared M F).Transport (Ix d I)) {D : Type} (Y : D → Vertex P I)
    (seed : ∀ j, Seed f d (band p R) (Y j) ((prepared M F).twist U)) :
    ∀ j, (prepared M F).pp.boundary.Related ((prepared M F).wire _)
      (fun a => (prepared M F).display a.1 U ((prepared M F).sight (Y j) d a.2)) := by
  obtain ⟨x, hx, L, tall⟩ := PathProfiles.Synchronization.synchronize (P := P) d T F hd
  intro j
  let X := Y j
  have hU := seed j
  have admissiblePair :=
    (PathCalibration.Calibration.calibrate (fun i v => (E i v).tailed) tall w (fitsBand p R) hU).admissiblePair H
  -- Return the geometric album entries.

  let Xlab (n : ℕ) := ComplexDigits (band p R n) (Ix d I)
  let W := (prepared M F).wire (Ix d I)
  let e (v : p.P) (i : f.I) : Xlab (f.n i) ≃+ Xlab (f.n i) :=
    returning _ (U v i)
  let y : W.Family Phase := fun v i q =>
    run (e v i).toEquiv (x i v (X.nominal w (f.n i) q) X.site)
  refine M.hear_band W y _ ?_ ?_ ?_
  · -- Positive caps
    exact ⟨1, fun v i q => (hx.cap _ _ _ _).run (e v i)⟩
  · -- Hatching of recordings; action lifted to the blocks.
    refine H.of_eventually admissiblePair (Filter.Eventually.of_forall fun i v θ => ?_)
    exact (T i v).readout_record_run Xlab (hx.cap _ _ _ _) (e v i)
  · -- Showing displayed profiles
    exact fun v q => (hx.represents v (X.tendsto_nominal f w q)).run (e v)

private lemma prime [Swap.RecoveryCriterion] [PathCalibration.Calibration] [PathProfiles.Synchronization] :
    (prepared M F).Prime := by
  intro P I _ _ X d hd U hU
  exact read_family M F d hd U (fun _ : Unit => X) (fun _ => hU) ()

end

public theorem measurement_at_rate
    (cal : Calibration.CalibrationExists) [TransmissionLaw] [Recenter.Laws]
    (grid : GridData.FiltrationExists) [MeasurementExistence] [Correspondence]
    [PathProfiles.Synchronization] [PathCalibration.Calibration] [Swap.RecoveryCriterion] :
    AtRate := by
  intro _
  obtain ⟨good, adj, sup⟩ := cal
  refine ⟨good, adj, fun β hβ => ?_⟩
  intro p lo hg N
  obtain ⟨f, E, -, kit, detect⟩ := sup p hg

  let : ∀ i v, (E i v).Kit := fun i v => (kit i v).some
  obtain ⟨B, A, ⟨T⟩⟩ := relay E
  obtain ⟨w, R, ⟨F⟩⟩ := simultaneous f A lo hβ.2 (signals grid T hβ) N
  obtain ⟨H, h⟩ := detect w
  obtain ⟨M⟩ := Correspondence.supplies h T
  exact ⟨_, prime M F⟩

open ArithmeticPlane MomentPacking Places PolyAction

/-- At one permitted rate and one prescribed pair, supply the actual
transported measurement needed for the moment inequality. -/
@[expose] public def SelectedDiagram : Prop :=
  ∀ [StateSpace.Facts] [Curves.ProGalois] [Flags.Generation],
    ∃ good : Places.Law → Prop, Places.Adjustable good ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (J : Type) [Fintype J] [DecidableEq J] (K : IntermediateField ℚ ℂ)
        (y z : Option ι → K) (U : Ultrafilter ℕ) (P : ApproxData J y z U),
        (∀ n, good (P.μ n)) → ∃ (δ : ℝ) (d m : ℕ), 0 < δ ∧
        TerminalSize (Fintype.card ι) δ d m ∧
        ∃ (a : Set.Ioo (0:ℝ) (P.η/2)) (e : PathDiagram y z d m)
          (s : MeasurementSystem (plan P a d) e.N δ) (σ : Mon J d → s.f.I → Arch),
          (∀ v i, σ v i ∈ P.packet (s.f.n i) (samplePoints J d v)) ∧
          s.Late (e.momentTransport P a s σ) e.g.G₃ e.g.F₃

set_option maxHeartbeats 1800000 in
public theorem measure_selected
    (cal : Calibration.CalibrationExists) [TransmissionLaw] [Recenter.Laws]
    (grid : GridData.FiltrationExists) [MeasurementExistence] [Correspondence]
    [PathProfiles.Synchronization] [PathCalibration.Calibration] [Swap.RecoveryCriterion] :
    SelectedDiagram := by
  intro _ _ _
  obtain ⟨good, adj, sup⟩ := cal
  refine ⟨good, adj, ?_⟩
  intro ι _ _ J _ _ K y z U P hp
  let β := 1 - P.η/4
  have hβ : β ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by unfold β; linarith [P.margin.2], by unfold β; linarith [P.margin.1]⟩
  let δ := (1-β)/2
  have pos : 0 < δ := div_pos (sub_pos.mpr hβ.2) (by norm_num)
  obtain ⟨d, m, sizes⟩ := TerminalSize.exists_pair (Fintype.card ι) pos
  let a : Set.Ioo (0:ℝ) (P.η/2) :=
    ⟨3*P.η/8, by constructor <;> linarith [P.margin.1]⟩
  have lo : 1 - (plan P a d).a < β := by
    change 1 - 3*P.η/8 < 1 - P.η/4
    linarith [P.margin.1]
  obtain ⟨e⟩ := PathDiagram.available P.adv d m
  obtain ⟨f, E, -, kit, detect⟩ := sup (plan P a d) hp
  let : ∀ i v, (E i v).Kit := fun i v => (kit i v).some
  obtain ⟨B, A, ⟨T⟩⟩ := relay E
  obtain ⟨w, R, ⟨F⟩⟩ := simultaneous f A lo hβ.2 (signals grid T hβ) e.N
  obtain ⟨H, h⟩ := detect w
  obtain ⟨M⟩ := Correspondence.supplies h T
  let s : MeasurementSystem (plan P a d) e.N δ := prepared M F
  obtain ⟨σ, mem, seeds, finish⟩ := e.execute_selected P a s
  refine ⟨δ, d, m, pos, sizes, a, e, s, σ, mem, finish ?_⟩
  exact read_family M F e.n e.deg_le (e.seedTransport P a s σ) e.target seeds

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

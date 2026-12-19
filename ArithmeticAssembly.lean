/- Adapted from OpenAI, openai/math, Schanuel/Proof.lean (Apache-2.0).
   Assemble the quantitative schedule and the selected diagram using
   the three required proof steps directly. The final reduction is local.
   See upstream/LICENSE and upstream/ORIGIN.md. -/
module

import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelayFinal
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof

public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Existence
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Criterion
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Obstruction
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Readout
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Stability
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Uniformity
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Measurements
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Horizontal
public import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Deviation
public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Sampling
public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Sequence
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Lifting
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Approximation
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.SiteStates
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Activation
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Lifting
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Decoding
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.GridData.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.MeanAgreement
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Realization
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Innovations
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Comparison
public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Puncture
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Center
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Support
public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule
public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Holomorphic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Uniformity
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.GaugeExistence
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Approximation
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Heights
import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Diagonal
import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Gap
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Construction
import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Embeddings
import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Detection
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width
import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Cost
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Active
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Scalar
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Length
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stabilization
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeLaws
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bridge
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Separation
import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingBounds
import OAI.NumberTheory.Transcendence.Schanuel.Disk.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.HalfPeriod
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Transport
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.UniformBounds
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Limit
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Existence
import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Occupation
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Contradiction
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Existence
import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Existence
import OAI.NumberTheory.Transcendence.Schanuel.Places.Existence
import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Extension
import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Concentration
import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Estimate
import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Existence
import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Existence
import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Shear
import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Truncation
import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Equivariance
import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Loops
import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Labeling
import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Synchronization
import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Linear
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Bounds
import OAI.NumberTheory.Transcendence.Schanuel.Recenter.Construction
import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Center
import OAI.NumberTheory.Transcendence.Schanuel.Return.Invariance
import OAI.NumberTheory.Transcendence.Schanuel.GridData.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.Swap.Recovery
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Holomorphic
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Continuity
import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Comparison
import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Kronecker
import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Blocks
import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Path
import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Stopping
import OAI.NumberTheory.Transcendence.Schanuel.Winding.Recovery
import OAI.NumberTheory.Transcendence.Schanuel.Window.ModeTail
import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Uniformity
import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Transport
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Action
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformLimit
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Interchange
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Return
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Composition
import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.BlockActions
import OAI.NumberTheory.Transcendence.Schanuel.Compression.Readout
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Gauge
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartments
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Displacement
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.AxialTests
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Selection

/-! # Measurement systems

Name shared proofs and the larger branches. A single-use implication
is applied where it is consumed. All inputs are explicit. -/

public section

namespace OAI.NumberTheory.Transcendence.Schanuel

private theorem TensorPrice.Laws.holds : TensorPrice.Laws :=
  @TensorPrice.of_estimates
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)

private theorem PathTransport.HasMarkedCover.holds : PathTransport.HasMarkedCover :=
  @PathTransport.HasMarkedCover.of_estimates
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assemblyStep
      (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
      (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled))

private theorem Presentation.Sound.holds : Presentation.Sound :=
  @Presentation.Sound.of_estimates
    (@Presentation.Kit.of_estimates)
    (@Presentation.Totals.of_estimates)

private theorem Presentation.HasInterchange.holds : Presentation.HasInterchange :=
  @Presentation.HasInterchange.of_estimates (@Presentation.Totals.of_estimates)

private theorem Leakage.CauchyBound.holds : Leakage.CauchyBound :=
  @Leakage.CauchyBound.of_estimates (@Leakage.ShearLaws.of_estimates)

private theorem Leakage.DiskCalibration.holds : Leakage.DiskCalibration :=
  @Leakage.DiskCalibration.of_estimates (@Meromorphic.TransportEstimates.of_estimates)

private theorem Microstates.Paired.holds : Microstates.Paired :=
  @Microstates.Paired.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@Microstates.RepDistance.of_estimates)
    (@Microstates.GLAction.of_estimates)

private theorem DiskExit.Elliptic.holds : DiskExit.Elliptic :=
  @DiskExit.Elliptic.of_estimates (@EllipticTwist.Potential.of_estimates)

private theorem VolumeComparison.DeviationBound.holds : VolumeComparison.DeviationBound :=
  @VolumeComparison.DeviationBound.of_estimates (@Presentation.TensorBound.Uniform.of_estimates)

private theorem PhaseTest.UniformPhaseBound.holds : PhaseTest.UniformPhaseBound :=
  @PhaseTest.UniformPhaseBound.of_estimates (@MatrixAction.LocalBound.of_estimates)

private theorem Return.Facts.holds : Return.Facts :=
  @Return.Facts.of_estimates (@DigitScale.Facts.of_estimates)

private theorem WeightCut.Contract.holds : WeightCut.Contract :=
  @WeightCut.Contract.of_estimates (@DigitScale.Facts.of_estimates)

private theorem Presentation.HasCellAction.holds : Presentation.HasCellAction :=
  @Presentation.HasCellAction.of_estimates (@Presentation.HasInterchange.holds)

private theorem EllipticReturn.UniformCalibration.holds : EllipticReturn.UniformCalibration :=
  @EllipticReturn.UniformCalibration.of_estimates
    (@EllipticReturn.ExistsLambda.of_estimates
      (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted.assemblyStep))
    (@EllipticReturn.Travel.of_estimates (@DiskReturn.StoppingDisks.of_estimates))
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@Leakage.DiskCalibration.holds)
    (@Meromorphic.TransportEstimates.of_estimates)
    (@Leakage.CauchyBound.holds)
    (@Leakage.ShearLaws.of_estimates)

private theorem PhaseTest.PhaseAttainment.holds : PhaseTest.PhaseAttainment :=
  @PhaseTest.PhaseAttainment.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@DiskExit.Elliptic.holds)
    (@PhaseTest.UniformPhaseBound.holds)

private theorem PathProfiles.Synchronization.holds : PathProfiles.Synchronization :=
  @PathProfiles.Synchronization.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@PathTransport.HasMarkedCover.holds)
    (@Leakage.CauchyBound.holds)
    (@Leakage.ShearLaws.of_estimates)
    (@Leakage.DiskCalibration.holds)
    (@DiskReturn.PathReturns.of_estimates (@DiskReturn.StoppingDisks.of_estimates))

private theorem DigitPhase.DecodingBounds.holds : DigitPhase.DecodingBounds :=
  @DigitPhase.DecodingBounds.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@PhaseTest.PhaseAttainment.holds)

private theorem ScalarTest.Bounds.holds : ScalarTest.Bounds :=
  @ScalarTest.Bounds.of_estimates
    (@DigitScale.Facts.of_estimates)
    (@DigitPhase.DecodingBounds.holds)
    (@MatrixAction.LocalBound.of_estimates)

private theorem DigitPhase.Facts.holds : DigitPhase.Facts :=
  @DigitPhase.Facts.of_estimates
    (@StateSpace.Proof.proveCalculus)
    (@DigitPhase.DecodingBounds.holds)

private theorem GHZ.Select.holds : GHZ.Select :=
  @GHZ.Select.of_estimates
    (@Presentation.Sound.holds)
    (@GHZ.Frames.of_estimates
      (@Presentation.HasInterchange.holds)
      (@Presentation.HasCellAction.holds))
    (@Presentation.HasCellAction.holds)
    (@GHZ.MetricLaw.of_estimates)
    (@GHZ.TestWidths.of_estimates)
    (@GHZ.GaugeExistence.of_estimates
      (@Presentation.HasInterchange.holds)
      (@GHZ.MetricLaw.of_estimates)
      (@GHZ.Repeat.of_estimates (@VolumeComparison.DeviationBound.holds))
      (@ExteriorCost.SwitchLimit.of_estimates))

private theorem Calibration.CalibrationExists.holds : Calibration.CalibrationExists :=
  @Calibration.CalibrationExists.of_estimates
    (@Presentation.Sound.holds)
    (@Presentation.HasInterchange.holds)
    (@Presentation.HasCellAction.holds)
    (@Circuit.Stabilize.of_estimates)
    (@Disk.HasSystem.of_estimates
      (@Presentation.HasInterchange.holds)
      (@Window.Supports.of_estimates (@Presentation.HasInterchange.holds)))
    (@ExteriorCost.MidpointBound.of_estimates)
    (@VolumeComparison.DeviationBound.holds)
    (@GHZ.Select.holds)
    (@Places.HasConicProfile.of_estimates
      (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
      (@TensorHeight.HeightObstruction.of_estimates
        (@TensorPrice.Laws.holds)
        (@Cube.of_estimates (@TensorPrice.Laws.holds)))
      (@ThermalPrice.BridgeBound.of_estimates
        (@OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay.assemblyStep)))
    (@Pairing.ClosedPairs.Universal.of_estimates
      (@Presentation.HasInterchange.holds)
      (@ModeTests.Law.of_estimates (@Presentation.HasInterchange.holds))
      (@Winding.Recovery.of_estimates (@Presentation.HasInterchange.holds)))

private theorem GridData.FiltrationExists.holds : GridData.FiltrationExists :=
  @GridData.FiltrationExists.of_estimates
    (@Microstates.Ready.of_estimates (@StateSpace.Proof.proveCalculus))
    (@DigitScale.Facts.of_estimates)
    (@MatrixAction.Realization.of_estimates)
    (@ScalarTest.Bounds.holds)
    (@ScalarTest.Lift.of_estimates
      (@Microstates.Seed.of_estimates
        (@DigitScale.Facts.of_estimates)
        (@Microstates.GLAction.of_estimates)
        (@Microstates.RepDistance.of_estimates))
      (@ScalarTest.Bounds.holds)
      (@DigitPhase.DecodingBounds.holds)
      (@PhaseTest.PhaseAttainment.holds))
    (@EllipticReturn.UniformCalibration.holds)
    (@EllipticReturn.SeedReturn.of_estimates
      (@ScalarTest.Bounds.holds)
      (@EllipticReturn.Seed.ThetaTransport.of_estimates
        (@StateSpace.Proof.proveCalculus)
        (@DigitPhase.Facts.holds)
        (@EllipticReturn.Seed.SingleReturn.of_estimates
          (@StateSpace.Proof.proveCalculus)
          (@DigitPhase.Facts.holds)
          (@DiskExit.Elliptic.holds)
          (@EllipticTwist.HasComparison.of_estimates
            (@EllipticTwist.HasTwist.of_estimates)
            (@MatrixAction.LocalBound.of_estimates))
          (@PhaseTest.CenterEstimate.of_estimates
            (@StateSpace.Proof.proveCalculus)
            (@PhaseTest.UniformPhaseBound.holds)))))
    (@BackwardExtension.SequenceExistence.of_estimates
      (@DigitScale.Facts.of_estimates)
      (@Return.Facts.holds)
      (@Return.BoundsStable.of_estimates
        (@DigitScale.Facts.of_estimates)
        (@Microstates.GLAction.of_estimates)
        (@Microstates.RepDistance.of_estimates)
        (@Microstates.Paired.holds)
        (@Return.Facts.holds)))
    (@Cylinder.UniformRule.ExistsRule.of_estimates
      (@Leakage.ShearLaws.of_estimates)
      (@StateSpace.Proof.proveCalculus)
      (@Cylinder.Turn.HolomorphicGain.of_estimates
        (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
        (@Leakage.CauchyBound.holds)
        (@DiskReturn.CylinderReturns.of_estimates (@DiskReturn.StoppingDisks.of_estimates))
        (@Meromorphic.TransportEstimates.of_estimates)
        (@Leakage.DiskCalibration.holds)))
    (@Cylinder.VeroneseInterpolation.of_estimates
      (@DigitScale.Facts.of_estimates)
      (@WeightCut.Contract.holds))
    (@Interpolation.HorizontalExtension.of_estimates
      (@DigitScale.Facts.of_estimates)
      (@Microstates.RepDistance.of_estimates)
      (@Microstates.GLAction.of_estimates)
      (@Microstates.Paired.holds))

private theorem supply_measurements {Goal : Prop}
    (build : Calibration.CalibrationExists → ∀ [TransmissionLaw] [Recenter.Laws],
      GridData.FiltrationExists → ∀ [MovingFlags.MeasurementExistence] [Calibration.Correspondence]
        [PathProfiles.Synchronization] [PathCalibration.Calibration] [Swap.RecoveryCriterion], Goal) :
    Goal :=
  @build
    (@Calibration.CalibrationExists.holds)
    (@TransmissionLaw.of_estimates (@ReadoutLaw.of_estimates))
    (@Recenter.Laws.of_estimates (@StateSpace.Proof.proveCalculus))
    (@GridData.FiltrationExists.holds)
    (@MovingFlags.MeasurementExistence.of_estimates
      (@DigitScale.Facts.of_estimates)
      (@WeightCut.Contract.holds))
    (@Calibration.Correspondence.of_estimates (@DiskDiagram.SampleCorrespondence.of_estimates))
    (@PathProfiles.Synchronization.holds)
    (@PathCalibration.Calibration.of_estimates
      (@PathTransport.LoopApproximation.of_estimates
        (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
        (@PathTransport.HasMarkedCover.holds)
        (@Meromorphic.TransportEstimates.of_estimates)
        (@Meromorphic.HeightEstimates.of_estimates
          (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)))
      (@Leakage.ShearLaws.of_estimates))
    (@Swap.RecoveryCriterion.of_estimates)

theorem Specialization.SelectedDiagram.holds : Specialization.SelectedDiagram :=
  supply_measurements (Goal := Specialization.SelectedDiagram) (@Specialization.measure_selected)

theorem Specialization.AtRate.holds : Specialization.AtRate :=
  supply_measurements (Goal := Specialization.AtRate) (@Specialization.measurement_at_rate)

theorem Specialization.SystemExistence.holds : Specialization.SystemExistence :=
  Specialization.AtRate.forget Specialization.AtRate.holds

end OAI.NumberTheory.Transcendence.Schanuel

#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.feasible
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.mass_h
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.Budget.weak
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists.of_estimates
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.measurement_at_rate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_sq
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.Budget.le_inv
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.matched
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.add
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.focus

#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_eq
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.padding_pos
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_grows
#print axioms OAI.NumberTheory.Transcendence.Schanuel.GridData.reserve
#print axioms OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.seed_edge
#print axioms OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_bandTest
#print axioms OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_length
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.blocks_le
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.gain
#print axioms OAI.NumberTheory.Transcendence.Schanuel.PathTransport.cheap_height_sq

#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute_selected
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.SelectedDiagram
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.measure_selected
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.SelectedDiagram.holds

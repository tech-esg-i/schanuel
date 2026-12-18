/- Adapted excerpt from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

import OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
public import OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
public import OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice

/-! # Algebraic independence and regulators of p-adic logarithms -/

public section

theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

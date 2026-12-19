module

/- Load the proof bodies on the selected paths inside the imported environment.
TraceProject independently checks all project objects reachable from Affine.Finish. -/
import all Affine.Ambient
import all ArithmeticAssembly
import all Affine.Estimates
import all Affine.Finish
import all Affine.FiniteBounds
import all Affine.LocalReduction
import all Affine.Logarithms
import all Affine.Measurement
import all OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import all OAI.NumberTheory.Transcendence.Schanuel.Calibration.Construction
import all OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
import all OAI.NumberTheory.Transcendence.Schanuel.Calibration.Embeddings
import all OAI.NumberTheory.Transcendence.Schanuel.Calibration.Scales
import all OAI.NumberTheory.Transcendence.Schanuel.Flags.Diagrams
import all OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation
import all OAI.NumberTheory.Transcendence.Schanuel.Flags.Weights
import all OAI.NumberTheory.Transcendence.Schanuel.GridData.Interpolation
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.Center
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.Codimension
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.DegreeSum
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.Mass
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rank
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex
import all OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep
import all OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation
import all OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching
import all OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Packing
import all OAI.NumberTheory.Transcendence.Schanuel.Osculation.IntegralDiagram
import all OAI.NumberTheory.Transcendence.Schanuel.Pairing.Detection
import all OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width
import all OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Estimate
import all OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Cost
import all OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Loops
import all OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Modes
import all OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Active
import all OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Bounds
import all OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Length
import all OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Register
import all OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Scalar
import all OAI.NumberTheory.Transcendence.Schanuel.Specialization.Boundary
import all OAI.NumberTheory.Transcendence.Schanuel.Specialization.Contradiction
import all OAI.NumberTheory.Transcendence.Schanuel.Specialization.Existence
import all Affine.Orders
import all Affine.Plane
import all Affine.Trace
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Inspect the kernel environment after directly importing the completed proof.
The verifier compiles this diagnostic separately, outside the proof tree. -/
open Lean

private def traceImportedProof (env : Environment) : IO Unit := do
  let root := `Schanuel.Affine.schanuel
  let kernel := env.toKernelEnv
  for n in ["OAI.NumberTheory.Transcendence.Schanuel.Conjecture.holds",
            "OAI.NumberTheory.Transcendence.Schanuel.NoCounterexample.holds",
            "OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.NoApproxData.holds"] do
    if (kernel.find? n.toName).isSome then
      throw <| IO.userError s!"unexpected imported declaration {n}"
  let mut seen : Std.HashMap Name (List Name) := {}
  let mut todo := #[root]
  seen := seen.insert root [root]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some ci := kernel.find? n | throw <| IO.userError s!"unknown declaration {n}"
    let path := seen[n]!
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then
        seen := seen.insert dep (dep :: path)
        if (`Schanuel).isPrefixOf dep ||
            (`OAI.NumberTheory.Transcendence.Schanuel).isPrefixOf dep ||
             ((`_private).isPrefixOf dep && dep.toString.contains "Schanuel") then
          todo := todo.push dep
  -- Always check the full main list, independent of the entry module name.
  let keys := [
    "Schanuel.Affine.fixed_budget",
    "Schanuel.Affine.arithmetic_budget",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.plane_budget",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.measurement_at_rate",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.from_schedule",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.fixed_budget",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.exclude_of_budget",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.FixedBudget.uniform",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds",
    "OAI.NumberTheory.Transcendence.Schanuel.Osculation.FiniteTests.exists_diagram",
    "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sample_inverse",
    "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.length_of_section",
    "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.section_iAct",
    "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.PackingBound.of_estimates",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.step_codim",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.simultaneous",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.shiftCount",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.real_mass",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.pay_rate",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_budget",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.near_affine",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.missed_ge",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.layer_cake",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_width",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_lower",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_forward",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_back",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.degree_mass",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.count",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.certificateOfExcess",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.adapt",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.aggregate",
    "Schanuel.FiniteBounds.choose_slope",
    "Schanuel.FiniteBounds.certificate",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.columns",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.slice_count",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.separate",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.product_le",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.interval",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.sum_width",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.width_step",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.pull_graded",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_near",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_linear",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Certificate.length_lt",
    "OAI.NumberTheory.Transcendence.Schanuel.Flags.levels",
    "OAI.NumberTheory.Transcendence.Schanuel.Flags.assemble",
    "OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation.of_estimates",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.mass_h",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.Budget.weak",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.feasible",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists.of_estimates",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.focus",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.add",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.matched",
    "Schanuel.LaurentDerivation.support_euler",
    "Schanuel.LaurentDerivation.derivative_leibniz",
    "Schanuel.LaurentDerivation.coeff_euler",
    "Schanuel.FiniteBounds.reserves",
    "Schanuel.FiniteBounds.exceeds",
    "Schanuel.FiniteBounds.endpoint",
    "OAI.NumberTheory.Transcendence.Schanuel.Specialization.choose_width",
    "OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.seed_edge",
    "OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_length",
    "OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_bandTest",
    "OAI.NumberTheory.Transcendence.Schanuel.PathTransport.cheap_height_sq",
    "OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.gain",
    "OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.blocks_le",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.split",
    "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.dilate",
    "OAI.NumberTheory.Transcendence.Schanuel.GridData.reserve",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_sq",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_grows",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_eq",
    "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.padding_pos",
    "Schanuel.LocalReduction.counterexample",
    "Schanuel.LocalReduction.plane",
    "Schanuel.ConstantPlane.integral",
    "Schanuel.ConstantPlane.orders",
    "Schanuel.AmbientResidues.projected",
    "Schanuel.FunctionFieldResidue.projected_residues",
    "Schanuel.Logarithms.log_independence",
    "OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled",
    "Schanuel.Estimates.arithmetic",
    "Schanuel.Measurement.of_budget"]
  if seen.contains "Schanuel.FiniteBounds.nine_groups".toName then throw <| IO.userError "auxiliary example on main path"
  if seen.contains "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.grouped".toName then throw <| IO.userError "auxiliary example on main path"
  if seen.contains "OAI.NumberTheory.Transcendence.Schanuel.JetBound.column_count".toName then throw <| IO.userError "auxiliary example on main path"
  if seen.contains "OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_three".toName then throw <| IO.userError "auxiliary example on main path"
  if seen.contains "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.translate".toName then throw <| IO.userError "auxiliary example on main path"
  for key in keys do
    let some path := seen[key.toName]? | throw <| IO.userError s!"no path to {key}"
    IO.println (String.intercalate " -> " (path.reverse.map toString))
  IO.println s!"Inspected {todo.size} declarations. Selected paths found."

run_cmd do
  traceImportedProof (← getEnv)

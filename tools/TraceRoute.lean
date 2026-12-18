module

/- Load the proof bodies on the selected paths inside the imported environment.
TraceProject independently checks all project objects reachable from Finish. -/
import all Ambient
import all ArithmeticAssembly
import all Estimates
import all Finish
import all FiniteBounds
import all LocalReduction
import all Logarithms
import all Measurement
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
import all Orders
import all Plane
import all Trace
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Inspect the kernel environment after directly importing the completed proof.
The verifier compiles this diagnostic separately, outside the proof tree. -/
open Lean

private def traceImportedProof (env : Environment) : IO Unit := do
  let m := `Finish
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
  let mut keys := ["Schanuel.LocalReduction.counterexample", "Schanuel.LocalReduction.plane",
    "Schanuel.ConstantPlane.integral","Schanuel.ConstantPlane.orders",
    "Schanuel.AmbientResidues.projected","Schanuel.FunctionFieldResidue.projected_residues",
    "Schanuel.Logarithms.log_independence","OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled",
    "Schanuel.Estimates.arithmetic", "Schanuel.Measurement.of_budget"]
  if m == `Finish then
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.padding_pos" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_eq" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_grows" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_sq" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.GridData.reserve" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.dilate" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.split" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.blocks_le" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.gain" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.PathTransport.cheap_height_sq" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_bandTest" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_length" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.seed_edge" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.choose_width" :: keys
    keys := "Schanuel.FiniteBounds.endpoint" :: keys
    keys := "Schanuel.FiniteBounds.exceeds" :: keys
    keys := "Schanuel.FiniteBounds.reserves" :: keys
    keys := "Schanuel.LaurentDerivation.coeff_euler" :: keys
    keys := "Schanuel.LaurentDerivation.derivative_leibniz" :: keys
    keys := "Schanuel.LaurentDerivation.support_euler" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.matched" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.add" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.focus" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists.of_estimates" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.feasible" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.Budget.weak" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.mass_h" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation.of_estimates" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Flags.assemble" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Flags.levels" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Certificate.length_lt" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_linear" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_near" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.pull_graded" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.width_step" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.sum_width" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.interval" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.product_le" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.separate" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.slice_count" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.columns" :: keys
    keys := "Schanuel.FiniteBounds.certificate" :: keys
    keys := "Schanuel.FiniteBounds.choose_slope" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.aggregate" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.adapt" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.certificateOfExcess" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.count" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.degree_mass" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_back" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_forward" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_lower" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_width" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.layer_cake" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.missed_ge" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.near_affine" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_budget" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.pay_rate" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.real_mass" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.shiftCount" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.simultaneous" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.step_codim" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.PackingBound.of_estimates" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.section_iAct" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.length_of_section" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sample_inverse" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Osculation.FiniteTests.exists_diagram" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.FixedBudget.uniform" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.exclude_of_budget" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.fixed_budget" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.from_schedule" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.measurement_at_rate" :: keys
    keys := "OAI.NumberTheory.Transcendence.Schanuel.Specialization.plane_budget" :: keys
    keys := "Schanuel.Affine.arithmetic_budget" :: keys
    keys := "Schanuel.Affine.fixed_budget" :: keys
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

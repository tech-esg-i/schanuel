#!/usr/bin/env python3
"""Check the ZIP, bind the logs to their source and independently parse Lean's axiom output.
This verifies the evidence format. Rebuild to recheck the mathematics."""
def module_name(n):
    # Short local names in the evidence tables correspond to Affine.* on disk.
    return n if n.startswith('OAI.') or n == 'ArithmeticAssembly' else 'Affine.' + n

import argparse, csv, hashlib, io, json, re, zipfile
from pathlib import Path
REVIEWED={
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.Construction',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.Packets',
    'OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems',
    'OAI.NumberTheory.Transcendence.Proofs.LogarithmIndependence',
    'OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence',
    'OAI.NumberTheory.Transcendence.Geo.Log.Constants',
    'OAI.NumberTheory.Transcendence.Geo.Log.DR',
    'OAI.NumberTheory.Transcendence.Geo.Log.HolSpace',
    'OAI.NumberTheory.Transcendence.Geo.Log.Space',
    'OAI.NumberTheory.Transcendence.Geo.Log.Subtheory',
    'OAI.NumberTheory.Transcendence.Geo.Topos.Rpush',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Construction',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Embeddings',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Scales',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection',
    'OAI.NumberTheory.Transcendence.Schanuel.Flags.Diagrams',
    'OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation',
    'OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment',
    'OAI.NumberTheory.Transcendence.Schanuel.Flags.Weights',
    'OAI.NumberTheory.Transcendence.Schanuel.GridData.Basic',
    'OAI.NumberTheory.Transcendence.Schanuel.GridData.Interpolation',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Center',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Codimension',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.DegreeSum',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Mass',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rank',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep',
    'OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Coordinates',
    'OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Innovations',
    'OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowAgreement',
    'OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Volume',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Packing',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Transport',
    'OAI.NumberTheory.Transcendence.Schanuel.Osculation.IntegralDiagram',
    'OAI.NumberTheory.Transcendence.Schanuel.Pairing.Polynomial',
    'OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width',
    'OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Cost',
    'OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Activation',
    'OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Active',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.Boundary',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.Contradiction',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.Existence',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.Measurements',
}
TRACKED={
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists.of_estimates',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.focus',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.SelectedPlaces.matched',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.add',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw.Test.feasible',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.Budget.weak',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.mass_h',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.padding_pos',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_eq',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_grows',
    'OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.threshold_sq',
    'OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation.of_estimates',
    'OAI.NumberTheory.Transcendence.Schanuel.Flags.assemble',
    'OAI.NumberTheory.Transcendence.Schanuel.Flags.levels',
    'OAI.NumberTheory.Transcendence.Schanuel.GridData.reserve',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Certificate.length_lt',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_linear',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_near',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.pull_graded',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.width_step',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.sum_width',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.interval',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.product_le',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.separate',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.slice_count',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.columns',
    'Schanuel.FiniteBounds.certificate',
    'Schanuel.FiniteBounds.choose_slope',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.aggregate',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.dilate',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.split',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.adapt',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.certificateOfExcess',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.count',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.degree_mass',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_back',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_forward',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_lower',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_width',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.layer_cake',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.missed_ge',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.near_affine',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_budget',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.pay_rate',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.real_mass',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.shiftCount',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.simultaneous',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.step_codim',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.PackingBound.of_estimates',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.section_iAct',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.length_of_section',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sample_inverse',
    'OAI.NumberTheory.Transcendence.Schanuel.Osculation.FiniteTests.exists_diagram',
    'OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.blocks_le',
    'OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width.gain',
    'OAI.NumberTheory.Transcendence.Schanuel.PathTransport.cheap_height_sq',
    'OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_bandTest',
    'OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.edge_length',
    'OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.seed_edge',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.FixedBudget.uniform',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.choose_width',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.exclude_of_budget',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.fixed_budget',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.from_schedule',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.measurement_at_rate',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.plane_budget',
    'Schanuel.FiniteBounds.endpoint',
    'Schanuel.FiniteBounds.exceeds',
    'Schanuel.FiniteBounds.reserves',
    'Schanuel.LaurentDerivation.coeff_euler',
    'Schanuel.LaurentDerivation.derivative_leibniz',
    'Schanuel.LaurentDerivation.support_euler',
}
SHEET_CORE={
    'Schanuel.Sheet.full_quotient',
    'Schanuel.Sheet.uniform',
    'Schanuel.Sheet.scheduled',
    'Schanuel.Sheet.induced_budget',
    'Schanuel.Sheet.common_frame',
    'Schanuel.Sheet.graded_cut',
    'Schanuel.Sheet.base_cut',
    'Schanuel.Sheet.base_arrow',
    'Schanuel.Sheet.row_arrow',
    'Schanuel.Sheet.length_lt',
    'Schanuel.Sheet.clash',
    'Schanuel.Sheet.gap_project',
    'Schanuel.Sheet.cut_commutes',
    'Schanuel.Sheet.cut_transport',
    'Schanuel.Sheet.cut_aff',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
    'Schanuel.Affine.quotient_budget',
    'Schanuel.FiniteBounds.endpoint',
}
SHEET_PATHS={
    'Schanuel.Affine.receiving_mean':SHEET_CORE | {
        'Schanuel.Sheet.receiving',
        'Schanuel.Sheet.diagonal_sequence',
        'Schanuel.Sheet.specialize',
        'Schanuel.Sheet.conjugate',
        'Schanuel.Sheet.rank_spread',
        'Schanuel.Sheet.rank_test',
        'Schanuel.Sheet.along',
        'Schanuel.Sheet.mean_le',
        'Schanuel.Sheet.flag_dim',
        'Schanuel.Sheet.duality',
        'Schanuel.Sheet.induced_eq',
    },
    'Schanuel.Affine.proposition71':SHEET_CORE | {
        'Schanuel.Sheet.transfer',
        'Schanuel.Sheet.arbitrary',
        'Schanuel.Sheet.pointwise',
        'Schanuel.Sheet.all_arch',
        'Schanuel.Sheet.stable',
        'Schanuel.Sheet.specialize',
        'Schanuel.Sheet.conjugate',
        'Schanuel.Sheet.rank_spread',
        'Schanuel.Sheet.rank_test',
        'Schanuel.Sheet.mean_le',
        'Schanuel.Sheet.flag_dim',
        'Schanuel.Sheet.duality',
        'Schanuel.Sheet.induced_eq',
        'Schanuel.Sheet.parameter',
    },
    'Schanuel.Affine.via_quotient':SHEET_CORE | {
        'Schanuel.Sheet.recover',
        'Schanuel.Sheet.diagonal',
        'Schanuel.Estimates.both',
        'OAI.NumberTheory.Transcendence.Schanuel.Specialization.exclude_of_budget',
        'OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_budget',
        'Schanuel.FiniteBounds.certificate',
    },
    'Schanuel.Affine.connected71':SHEET_CORE | {
        'Schanuel.Sheet.transfer',
        'Schanuel.Sheet.arbitrary',
        'Schanuel.Sheet.pointwise',
        'Schanuel.Sheet.all_arch',
        'Schanuel.Sheet.stable',
        'Schanuel.Sheet.specialize',
        'Schanuel.Sheet.conjugate',
        'Schanuel.Sheet.rank_spread',
        'Schanuel.Sheet.rank_test',
        'Schanuel.Sheet.mean_le',
        'Schanuel.Sheet.flag_dim',
        'Schanuel.Sheet.duality',
        'Schanuel.Sheet.induced_eq',
        'Schanuel.Sheet.parameter',
        'Schanuel.Affine.proposition71',
        'Schanuel.Sheet.connected',
        'Schanuel.Sheet.by_constant',
        'Schanuel.Sheet.constant',
        'Schanuel.Sheet.one_sided',
        'Schanuel.Sheet.rank_control',
        'Schanuel.Sheet.difference',
        'Schanuel.Sheet.tail_range',
        'Schanuel.Sheet.control_from_gap',
        'Schanuel.Sheet.zero_pattern',
        'Schanuel.Sheet.high_minor',
    },
    'Schanuel.Affine.packet71':SHEET_CORE | {
        'Schanuel.Sheet.packet',
        'Schanuel.Sheet.reader_exists',
        'Schanuel.Sheet.regular_exists',
        'Schanuel.Sheet.Regular.formula',
        'Schanuel.Sheet.family_exists',
        'Schanuel.Sheet.tests_exist',
        'Schanuel.Sheet.original_sequence',
        'Schanuel.Sheet.reindex',
        'Schanuel.Sheet.read_back',
        'Schanuel.Sheet.evaluation_rank',
        'Schanuel.Sheet.all_arch',
        'Schanuel.Sheet.stable',
        'Schanuel.Sheet.specialize',
        'Schanuel.Sheet.conjugate',
        'Schanuel.Sheet.rank_spread',
        'Schanuel.Sheet.rank_test',
        'Schanuel.Sheet.mean_le',
        'Schanuel.Sheet.flag_dim',
        'Schanuel.Sheet.duality',
        'Schanuel.Sheet.induced_eq',
        'Schanuel.Sheet.to_sheets',
        'Schanuel.Sheet.constant',
        'Schanuel.Sheet.one_sided',
        'Schanuel.Sheet.rank_control',
        'Schanuel.Sheet.difference',
        'Schanuel.Sheet.tail_range',
        'Schanuel.Sheet.control_from_gap',
        'Schanuel.Sheet.zero_pattern',
        'Schanuel.Sheet.high_minor',
        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.calendar',
        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
        'Schanuel.Estimates.sheet_orbits',
        'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
        'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
    },
    'Schanuel.Affine.coordinate71':SHEET_CORE | {
        'Schanuel.Sheet.packet',
        'Schanuel.Sheet.reader_exists',
        'Schanuel.Sheet.regular_exists',
        'Schanuel.Sheet.Regular.formula',
        'Schanuel.Sheet.family_exists',
        'Schanuel.Sheet.tests_exist',
        'Schanuel.Sheet.original_sequence',
        'Schanuel.Sheet.reindex',
        'Schanuel.Sheet.read_back',
        'Schanuel.Sheet.evaluation_rank',
        'Schanuel.Sheet.all_arch',
        'Schanuel.Sheet.stable',
        'Schanuel.Sheet.specialize',
        'Schanuel.Sheet.conjugate',
        'Schanuel.Sheet.rank_spread',
        'Schanuel.Sheet.rank_test',
        'Schanuel.Sheet.mean_le',
        'Schanuel.Sheet.flag_dim',
        'Schanuel.Sheet.duality',
        'Schanuel.Sheet.induced_eq',
        'Schanuel.Sheet.to_sheets',
        'Schanuel.Sheet.constant',
        'Schanuel.Sheet.one_sided',
        'Schanuel.Sheet.rank_control',
        'Schanuel.Sheet.difference',
        'Schanuel.Sheet.tail_range',
        'Schanuel.Sheet.control_from_gap',
        'Schanuel.Sheet.zero_pattern',
        'Schanuel.Sheet.high_minor',
        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.calendar',
        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
        'Schanuel.Estimates.sheet_orbits',
        'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
        'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
        'Schanuel.Affine.packet71',
        'Schanuel.Sheet.coordinates',
        'Schanuel.Sheet.from_coordinates',
        'Schanuel.Sheet.coordinate_match',
        'Schanuel.Sheet.Regular.arch',
        'Schanuel.Sheet.continuous_late',
        'Schanuel.Sheet.Regular.near',
    },
    'Schanuel.Affine.fine71':SHEET_CORE | {
        'Schanuel.Sheet.reader_exists',
        'Schanuel.Sheet.regular_exists',
        'Schanuel.Sheet.Regular.formula',
        'Schanuel.Sheet.family_exists',
        'Schanuel.Sheet.tests_exist',
        'Schanuel.Sheet.original_sequence',
        'Schanuel.Sheet.reindex',
        'Schanuel.Sheet.read_back',
        'Schanuel.Sheet.evaluation_rank',
        'Schanuel.Sheet.all_arch',
        'Schanuel.Sheet.stable',
        'Schanuel.Sheet.specialize',
        'Schanuel.Sheet.conjugate',
        'Schanuel.Sheet.rank_spread',
        'Schanuel.Sheet.rank_test',
        'Schanuel.Sheet.mean_le',
        'Schanuel.Sheet.flag_dim',
        'Schanuel.Sheet.duality',
        'Schanuel.Sheet.induced_eq',
        'Schanuel.Sheet.one_sided',
        'Schanuel.Sheet.rank_control',
        'Schanuel.Sheet.difference',
        'Schanuel.Sheet.tail_range',
        'Schanuel.Sheet.zero_pattern',
        'Schanuel.Sheet.high_minor',
        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
        'Schanuel.Estimates.sheet_orbits',
        'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
        'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.chart_calendar',
        'Schanuel.Sheet.fine',
        'Schanuel.Sheet.coordinate_match',
        'Schanuel.Sheet.Regular.arch',
        'Schanuel.Sheet.Regular.near',
        'Schanuel.Sheet.Chart.gap',
        'Schanuel.Sheet.Chart.grows',
        'Schanuel.Sheet.Chart.budget',
        'Schanuel.Sheet.Chart.vanishing',
        'Schanuel.Sheet.Chart.inverse',
        'Schanuel.Sheet.Chart.coefficient',
        'Schanuel.Sheet.Chart.entry',
        'Schanuel.Sheet.Chart.approaches',
        'Schanuel.Sheet.Chart.test_entry',
        'Schanuel.Sheet.Chart.bounded_map',
        'Schanuel.Sheet.Chart.det_mem',
        'Schanuel.Sheet.Chart.all_minors',
        'Schanuel.Sheet.Chart.point_le',
        'Schanuel.Sheet.Chart.every_point',
    },
}
ROOTS=("Schanuel.Affine.schanuel","Schanuel.Affine.differential")
SHEET_PATHS.update({'Schanuel.Affine.analytic71': {'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
                                'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
                                'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
                                'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
                                'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
                                'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
                                'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
                                'Schanuel.Affine.matched71',
                                'Schanuel.Affine.quotient_budget',
                                'Schanuel.Base.analytic_lift',
                                'Schanuel.Base.derivative_word',
                                'Schanuel.Base.direction',
                                'Schanuel.Base.exactness',
                                'Schanuel.Base.finite_lift',
                                'Schanuel.Base.identification',
                                'Schanuel.Base.moving_translation',
                                'Schanuel.Base.normalized_span',
                                'Schanuel.Base.postcompose',
                                'Schanuel.Base.product_rule',
                                'Schanuel.Base.rational_lift',
                                'Schanuel.Base.read_step',
                                'Schanuel.Base.row_order',
                                'Schanuel.Base.shift_deriv',
                                'Schanuel.Base.shift_step',
                                'Schanuel.Base.unique_branch',
                                'Schanuel.Base.word_span',
                                'Schanuel.Estimates.sheet_orbits',
                                'Schanuel.FiniteBounds.endpoint',
                                'Schanuel.Sheet.Chart.agrees',
                                'Schanuel.Sheet.Chart.all_minors',
                                'Schanuel.Sheet.Chart.approaches',
                                'Schanuel.Sheet.Chart.bounded_map',
                                'Schanuel.Sheet.Chart.branch',
                                'Schanuel.Sheet.Chart.budget',
                                'Schanuel.Sheet.Chart.coefficient',
                                'Schanuel.Sheet.Chart.comparison',
                                'Schanuel.Sheet.Chart.det_mem',
                                'Schanuel.Sheet.Chart.entry',
                                'Schanuel.Sheet.Chart.every_point',
                                'Schanuel.Sheet.Chart.gap',
                                'Schanuel.Sheet.Chart.grows',
                                'Schanuel.Sheet.Chart.inverse',
                                'Schanuel.Sheet.Chart.kernel_scale',
                                'Schanuel.Sheet.Chart.mean_eq',
                                'Schanuel.Sheet.Chart.moving_line',
                                'Schanuel.Sheet.Chart.normalized_in_plane',
                                'Schanuel.Sheet.Chart.on_base',
                                'Schanuel.Sheet.Chart.orbit_plane',
                                'Schanuel.Sheet.Chart.point_le',
                                'Schanuel.Sheet.Chart.relation',
                                'Schanuel.Sheet.Chart.represents',
                                'Schanuel.Sheet.Chart.step_eq',
                                'Schanuel.Sheet.Chart.test_entry',
                                'Schanuel.Sheet.Chart.vanishing',
                                'Schanuel.Sheet.Chart.view_exists',
                                'Schanuel.Sheet.Regular.arch',
                                'Schanuel.Sheet.Regular.formula',
                                'Schanuel.Sheet.Regular.near',
                                'Schanuel.Sheet.all_arch',
                                'Schanuel.Sheet.analytic',
                                'Schanuel.Sheet.base_arrow',
                                'Schanuel.Sheet.base_cut',
                                'Schanuel.Sheet.clash',
                                'Schanuel.Sheet.common_frame',
                                'Schanuel.Sheet.conjugate',
                                'Schanuel.Sheet.coordinate_match',
                                'Schanuel.Sheet.cut_aff',
                                'Schanuel.Sheet.cut_commutes',
                                'Schanuel.Sheet.cut_transport',
                                'Schanuel.Sheet.difference',
                                'Schanuel.Sheet.duality',
                                'Schanuel.Sheet.evaluation_rank',
                                'Schanuel.Sheet.flag_dim',
                                'Schanuel.Sheet.full_quotient',
                                'Schanuel.Sheet.gap_project',
                                'Schanuel.Sheet.graded_cut',
                                'Schanuel.Sheet.high_minor',
                                'Schanuel.Sheet.induced_budget',
                                'Schanuel.Sheet.induced_eq',
                                'Schanuel.Sheet.length_lt',
                                'Schanuel.Sheet.matched',
                                'Schanuel.Sheet.mean_le',
                                'Schanuel.Sheet.one_sided',
                                'Schanuel.Sheet.original_sequence',
                                'Schanuel.Sheet.rank_control',
                                'Schanuel.Sheet.rank_spread',
                                'Schanuel.Sheet.rank_test',
                                'Schanuel.Sheet.read_back',
                                'Schanuel.Sheet.reader_exists',
                                'Schanuel.Sheet.regular_exists',
                                'Schanuel.Sheet.reindex',
                                'Schanuel.Sheet.row_arrow',
                                'Schanuel.Sheet.scheduled',
                                'Schanuel.Sheet.specialize',
                                'Schanuel.Sheet.stable',
                                'Schanuel.Sheet.tail_range',
                                'Schanuel.Sheet.tests_exist',
                                'Schanuel.Sheet.uniform',
                                'Schanuel.Sheet.zero_pattern'},
 'Schanuel.Affine.analytic_statement': {'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
                                        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
                                        'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough',
                                        'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count',
                                        'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
                                        'OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge',
                                        'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
                                        'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
                                        'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
                                        'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
                                        'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
                                        'Schanuel.Affine.analytic71',
                                        'Schanuel.Affine.matched71',
                                        'Schanuel.Affine.quotient_budget',
                                        'Schanuel.Affine.via_analytic',
                                        'Schanuel.Base.analytic_lift',
                                        'Schanuel.Base.derivative_word',
                                        'Schanuel.Base.direction',
                                        'Schanuel.Base.exactness',
                                        'Schanuel.Base.finite_lift',
                                        'Schanuel.Base.identification',
                                        'Schanuel.Base.moving_translation',
                                        'Schanuel.Base.normalized_span',
                                        'Schanuel.Base.postcompose',
                                        'Schanuel.Base.product_rule',
                                        'Schanuel.Base.rational_lift',
                                        'Schanuel.Base.read_step',
                                        'Schanuel.Base.row_order',
                                        'Schanuel.Base.shift_deriv',
                                        'Schanuel.Base.shift_step',
                                        'Schanuel.Base.unique_branch',
                                        'Schanuel.Base.word_span',
                                        'Schanuel.Estimates.sheet_orbits',
                                        'Schanuel.FiniteBounds.endpoint',
                                        'Schanuel.LocalReduction.counterexample',
                                        'Schanuel.LocalReduction.plane',
                                        'Schanuel.Logarithms.log_independence',
                                        'Schanuel.MovingEnd.both',
                                        'Schanuel.MovingEnd.descend',
                                        'Schanuel.MovingEnd.differential',
                                        'Schanuel.PeriodBasis.minimal_period_of_failure',
                                        'Schanuel.Sheet.Chart.agrees',
                                        'Schanuel.Sheet.Chart.all_minors',
                                        'Schanuel.Sheet.Chart.approaches',
                                        'Schanuel.Sheet.Chart.at_most',
                                        'Schanuel.Sheet.Chart.bounded_map',
                                        'Schanuel.Sheet.Chart.branch',
                                        'Schanuel.Sheet.Chart.budget',
                                        'Schanuel.Sheet.Chart.coefficient',
                                        'Schanuel.Sheet.Chart.comparison',
                                        'Schanuel.Sheet.Chart.det_mem',
                                        'Schanuel.Sheet.Chart.entry',
                                        'Schanuel.Sheet.Chart.escape',
                                        'Schanuel.Sheet.Chart.every_point',
                                        'Schanuel.Sheet.Chart.exclude',
                                        'Schanuel.Sheet.Chart.gap',
                                        'Schanuel.Sheet.Chart.grows',
                                        'Schanuel.Sheet.Chart.inverse',
                                        'Schanuel.Sheet.Chart.kernel_scale',
                                        'Schanuel.Sheet.Chart.mean_eq',
                                        'Schanuel.Sheet.Chart.moving_line',
                                        'Schanuel.Sheet.Chart.normalized_in_plane',
                                        'Schanuel.Sheet.Chart.on_base',
                                        'Schanuel.Sheet.Chart.orbit_plane',
                                        'Schanuel.Sheet.Chart.point_le',
                                        'Schanuel.Sheet.Chart.relation',
                                        'Schanuel.Sheet.Chart.represents',
                                        'Schanuel.Sheet.Chart.same_mean',
                                        'Schanuel.Sheet.Chart.selected_of_analytic',
                                        'Schanuel.Sheet.Chart.step_eq',
                                        'Schanuel.Sheet.Chart.test_entry',
                                        'Schanuel.Sheet.Chart.vanishing',
                                        'Schanuel.Sheet.Chart.view_exists',
                                        'Schanuel.Sheet.Regular.arch',
                                        'Schanuel.Sheet.Regular.formula',
                                        'Schanuel.Sheet.Regular.near',
                                        'Schanuel.Sheet.all_arch',
                                        'Schanuel.Sheet.analytic',
                                        'Schanuel.Sheet.analytic_exclusion',
                                        'Schanuel.Sheet.base_arrow',
                                        'Schanuel.Sheet.base_cut',
                                        'Schanuel.Sheet.clash',
                                        'Schanuel.Sheet.common_frame',
                                        'Schanuel.Sheet.conjugate',
                                        'Schanuel.Sheet.coordinate_match',
                                        'Schanuel.Sheet.count_below',
                                        'Schanuel.Sheet.cut_aff',
                                        'Schanuel.Sheet.cut_commutes',
                                        'Schanuel.Sheet.cut_connection',
                                        'Schanuel.Sheet.cut_extension',
                                        'Schanuel.Sheet.cut_jet',
                                        'Schanuel.Sheet.cut_plane',
                                        'Schanuel.Sheet.cut_transport',
                                        'Schanuel.Sheet.difference',
                                        'Schanuel.Sheet.duality',
                                        'Schanuel.Sheet.evaluation_rank',
                                        'Schanuel.Sheet.excess',
                                        'Schanuel.Sheet.flag_dim',
                                        'Schanuel.Sheet.full_quotient',
                                        'Schanuel.Sheet.gap_project',
                                        'Schanuel.Sheet.graded_cut',
                                        'Schanuel.Sheet.high_minor',
                                        'Schanuel.Sheet.induced_budget',
                                        'Schanuel.Sheet.induced_eq',
                                        'Schanuel.Sheet.length_lt',
                                        'Schanuel.Sheet.matched',
                                        'Schanuel.Sheet.mean_le',
                                        'Schanuel.Sheet.one_sided',
                                        'Schanuel.Sheet.original_sequence',
                                        'Schanuel.Sheet.packet_excess',
                                        'Schanuel.Sheet.rank_control',
                                        'Schanuel.Sheet.rank_spread',
                                        'Schanuel.Sheet.rank_test',
                                        'Schanuel.Sheet.read_back',
                                        'Schanuel.Sheet.reader_exists',
                                        'Schanuel.Sheet.regular_exists',
                                        'Schanuel.Sheet.reindex',
                                        'Schanuel.Sheet.row_arrow',
                                        'Schanuel.Sheet.scheduled',
                                        'Schanuel.Sheet.specialize',
                                        'Schanuel.Sheet.stable',
                                        'Schanuel.Sheet.tail_range',
                                        'Schanuel.Sheet.tests_exist',
                                        'Schanuel.Sheet.uniform',
                                        'Schanuel.Sheet.zero_pattern',
                                        'Schanuel.schanuel_of_differential'},
 'Schanuel.Affine.matched71': {'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
                               'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
                               'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
                               'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
                               'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
                               'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
                               'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
                               'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
                               'Schanuel.Affine.quotient_budget',
                               'Schanuel.Estimates.sheet_orbits',
                               'Schanuel.FiniteBounds.endpoint',
                               'Schanuel.Sheet.Chart.all_minors',
                               'Schanuel.Sheet.Chart.approaches',
                               'Schanuel.Sheet.Chart.bounded_map',
                               'Schanuel.Sheet.Chart.branch',
                               'Schanuel.Sheet.Chart.budget',
                               'Schanuel.Sheet.Chart.coefficient',
                               'Schanuel.Sheet.Chart.det_mem',
                               'Schanuel.Sheet.Chart.entry',
                               'Schanuel.Sheet.Chart.every_point',
                               'Schanuel.Sheet.Chart.gap',
                               'Schanuel.Sheet.Chart.grows',
                               'Schanuel.Sheet.Chart.inverse',
                               'Schanuel.Sheet.Chart.orbit_plane',
                               'Schanuel.Sheet.Chart.point_le',
                               'Schanuel.Sheet.Chart.test_entry',
                               'Schanuel.Sheet.Chart.vanishing',
                               'Schanuel.Sheet.Regular.arch',
                               'Schanuel.Sheet.Regular.formula',
                               'Schanuel.Sheet.Regular.near',
                               'Schanuel.Sheet.all_arch',
                               'Schanuel.Sheet.base_arrow',
                               'Schanuel.Sheet.base_cut',
                               'Schanuel.Sheet.clash',
                               'Schanuel.Sheet.common_frame',
                               'Schanuel.Sheet.conjugate',
                               'Schanuel.Sheet.coordinate_match',
                               'Schanuel.Sheet.cut_aff',
                               'Schanuel.Sheet.cut_commutes',
                               'Schanuel.Sheet.cut_transport',
                               'Schanuel.Sheet.difference',
                               'Schanuel.Sheet.duality',
                               'Schanuel.Sheet.evaluation_rank',
                               'Schanuel.Sheet.flag_dim',
                               'Schanuel.Sheet.full_quotient',
                               'Schanuel.Sheet.gap_project',
                               'Schanuel.Sheet.graded_cut',
                               'Schanuel.Sheet.high_minor',
                               'Schanuel.Sheet.induced_budget',
                               'Schanuel.Sheet.induced_eq',
                               'Schanuel.Sheet.length_lt',
                               'Schanuel.Sheet.matched',
                               'Schanuel.Sheet.mean_le',
                               'Schanuel.Sheet.one_sided',
                               'Schanuel.Sheet.original_sequence',
                               'Schanuel.Sheet.rank_control',
                               'Schanuel.Sheet.rank_spread',
                               'Schanuel.Sheet.rank_test',
                               'Schanuel.Sheet.read_back',
                               'Schanuel.Sheet.reader_exists',
                               'Schanuel.Sheet.regular_exists',
                               'Schanuel.Sheet.reindex',
                               'Schanuel.Sheet.row_arrow',
                               'Schanuel.Sheet.scheduled',
                               'Schanuel.Sheet.specialize',
                               'Schanuel.Sheet.stable',
                               'Schanuel.Sheet.tail_range',
                               'Schanuel.Sheet.tests_exist',
                               'Schanuel.Sheet.uniform',
                               'Schanuel.Sheet.zero_pattern'},
 'Schanuel.Affine.period_lower': {'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge',
                                  'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
                                  'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
                                  'Schanuel.Affine.analytic71',
                                  'Schanuel.Affine.matched71',
                                  'Schanuel.Affine.quotient_budget',
                                  'Schanuel.Base.analytic_lift',
                                  'Schanuel.Base.derivative_word',
                                  'Schanuel.Base.direction',
                                  'Schanuel.Base.exactness',
                                  'Schanuel.Base.finite_lift',
                                  'Schanuel.Base.identification',
                                  'Schanuel.Base.moving_translation',
                                  'Schanuel.Base.normalized_span',
                                  'Schanuel.Base.postcompose',
                                  'Schanuel.Base.product_rule',
                                  'Schanuel.Base.rational_lift',
                                  'Schanuel.Base.read_step',
                                  'Schanuel.Base.row_order',
                                  'Schanuel.Base.shift_deriv',
                                  'Schanuel.Base.shift_step',
                                  'Schanuel.Base.unique_branch',
                                  'Schanuel.Base.word_span',
                                  'Schanuel.Estimates.sheet_orbits',
                                  'Schanuel.FiniteBounds.endpoint',
                                  'Schanuel.LocalReduction.counterexample',
                                  'Schanuel.LocalReduction.plane',
                                  'Schanuel.Logarithms.log_independence',
                                  'Schanuel.MovingEnd.descend',
                                  'Schanuel.MovingEnd.from_drop',
                                  'Schanuel.Sheet.Chart.agrees',
                                  'Schanuel.Sheet.Chart.all_minors',
                                  'Schanuel.Sheet.Chart.approaches',
                                  'Schanuel.Sheet.Chart.at_most',
                                  'Schanuel.Sheet.Chart.bounded_map',
                                  'Schanuel.Sheet.Chart.branch',
                                  'Schanuel.Sheet.Chart.budget',
                                  'Schanuel.Sheet.Chart.coefficient',
                                  'Schanuel.Sheet.Chart.comparison',
                                  'Schanuel.Sheet.Chart.det_mem',
                                  'Schanuel.Sheet.Chart.entry',
                                  'Schanuel.Sheet.Chart.escape',
                                  'Schanuel.Sheet.Chart.every_point',
                                  'Schanuel.Sheet.Chart.exclude',
                                  'Schanuel.Sheet.Chart.gap',
                                  'Schanuel.Sheet.Chart.grows',
                                  'Schanuel.Sheet.Chart.inverse',
                                  'Schanuel.Sheet.Chart.kernel_scale',
                                  'Schanuel.Sheet.Chart.mean_eq',
                                  'Schanuel.Sheet.Chart.moving_line',
                                  'Schanuel.Sheet.Chart.normalized_in_plane',
                                  'Schanuel.Sheet.Chart.on_base',
                                  'Schanuel.Sheet.Chart.orbit_plane',
                                  'Schanuel.Sheet.Chart.point_le',
                                  'Schanuel.Sheet.Chart.relation',
                                  'Schanuel.Sheet.Chart.represents',
                                  'Schanuel.Sheet.Chart.same_mean',
                                  'Schanuel.Sheet.Chart.selected_of_analytic',
                                  'Schanuel.Sheet.Chart.step_eq',
                                  'Schanuel.Sheet.Chart.test_entry',
                                  'Schanuel.Sheet.Chart.vanishing',
                                  'Schanuel.Sheet.Chart.view_exists',
                                  'Schanuel.Sheet.Regular.arch',
                                  'Schanuel.Sheet.Regular.formula',
                                  'Schanuel.Sheet.Regular.near',
                                  'Schanuel.Sheet.all_arch',
                                  'Schanuel.Sheet.analytic',
                                  'Schanuel.Sheet.analytic_exclusion',
                                  'Schanuel.Sheet.base_arrow',
                                  'Schanuel.Sheet.base_cut',
                                  'Schanuel.Sheet.clash',
                                  'Schanuel.Sheet.common_frame',
                                  'Schanuel.Sheet.conjugate',
                                  'Schanuel.Sheet.coordinate_match',
                                  'Schanuel.Sheet.count_below',
                                  'Schanuel.Sheet.cut_aff',
                                  'Schanuel.Sheet.cut_commutes',
                                  'Schanuel.Sheet.cut_connection',
                                  'Schanuel.Sheet.cut_extension',
                                  'Schanuel.Sheet.cut_jet',
                                  'Schanuel.Sheet.cut_plane',
                                  'Schanuel.Sheet.cut_transport',
                                  'Schanuel.Sheet.difference',
                                  'Schanuel.Sheet.duality',
                                  'Schanuel.Sheet.evaluation_rank',
                                  'Schanuel.Sheet.excess',
                                  'Schanuel.Sheet.flag_dim',
                                  'Schanuel.Sheet.full_quotient',
                                  'Schanuel.Sheet.gap_project',
                                  'Schanuel.Sheet.graded_cut',
                                  'Schanuel.Sheet.high_minor',
                                  'Schanuel.Sheet.induced_budget',
                                  'Schanuel.Sheet.induced_eq',
                                  'Schanuel.Sheet.length_lt',
                                  'Schanuel.Sheet.matched',
                                  'Schanuel.Sheet.mean_le',
                                  'Schanuel.Sheet.one_sided',
                                  'Schanuel.Sheet.original_sequence',
                                  'Schanuel.Sheet.packet_excess',
                                  'Schanuel.Sheet.rank_control',
                                  'Schanuel.Sheet.rank_spread',
                                  'Schanuel.Sheet.rank_test',
                                  'Schanuel.Sheet.read_back',
                                  'Schanuel.Sheet.reader_exists',
                                  'Schanuel.Sheet.regular_exists',
                                  'Schanuel.Sheet.reindex',
                                  'Schanuel.Sheet.row_arrow',
                                  'Schanuel.Sheet.scheduled',
                                  'Schanuel.Sheet.specialize',
                                  'Schanuel.Sheet.stable',
                                  'Schanuel.Sheet.tail_range',
                                  'Schanuel.Sheet.tests_exist',
                                  'Schanuel.Sheet.uniform',
                                  'Schanuel.Sheet.zero_pattern'},
 'Schanuel.Affine.via_analytic': {'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
                                  'OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge',
                                  'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
                                  'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
                                  'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
                                  'Schanuel.Affine.analytic71',
                                  'Schanuel.Affine.matched71',
                                  'Schanuel.Affine.quotient_budget',
                                  'Schanuel.Base.analytic_lift',
                                  'Schanuel.Base.derivative_word',
                                  'Schanuel.Base.direction',
                                  'Schanuel.Base.exactness',
                                  'Schanuel.Base.finite_lift',
                                  'Schanuel.Base.identification',
                                  'Schanuel.Base.moving_translation',
                                  'Schanuel.Base.normalized_span',
                                  'Schanuel.Base.postcompose',
                                  'Schanuel.Base.product_rule',
                                  'Schanuel.Base.rational_lift',
                                  'Schanuel.Base.read_step',
                                  'Schanuel.Base.row_order',
                                  'Schanuel.Base.shift_deriv',
                                  'Schanuel.Base.shift_step',
                                  'Schanuel.Base.unique_branch',
                                  'Schanuel.Base.word_span',
                                  'Schanuel.Estimates.sheet_orbits',
                                  'Schanuel.FiniteBounds.endpoint',
                                  'Schanuel.LocalReduction.counterexample',
                                  'Schanuel.LocalReduction.plane',
                                  'Schanuel.Logarithms.log_independence',
                                  'Schanuel.MovingEnd.both',
                                  'Schanuel.MovingEnd.descend',
                                  'Schanuel.MovingEnd.differential',
                                  'Schanuel.PeriodBasis.minimal_period_of_failure',
                                  'Schanuel.Sheet.Chart.agrees',
                                  'Schanuel.Sheet.Chart.all_minors',
                                  'Schanuel.Sheet.Chart.approaches',
                                  'Schanuel.Sheet.Chart.at_most',
                                  'Schanuel.Sheet.Chart.bounded_map',
                                  'Schanuel.Sheet.Chart.branch',
                                  'Schanuel.Sheet.Chart.budget',
                                  'Schanuel.Sheet.Chart.coefficient',
                                  'Schanuel.Sheet.Chart.comparison',
                                  'Schanuel.Sheet.Chart.det_mem',
                                  'Schanuel.Sheet.Chart.entry',
                                  'Schanuel.Sheet.Chart.escape',
                                  'Schanuel.Sheet.Chart.every_point',
                                  'Schanuel.Sheet.Chart.exclude',
                                  'Schanuel.Sheet.Chart.gap',
                                  'Schanuel.Sheet.Chart.grows',
                                  'Schanuel.Sheet.Chart.inverse',
                                  'Schanuel.Sheet.Chart.kernel_scale',
                                  'Schanuel.Sheet.Chart.mean_eq',
                                  'Schanuel.Sheet.Chart.moving_line',
                                  'Schanuel.Sheet.Chart.normalized_in_plane',
                                  'Schanuel.Sheet.Chart.on_base',
                                  'Schanuel.Sheet.Chart.orbit_plane',
                                  'Schanuel.Sheet.Chart.point_le',
                                  'Schanuel.Sheet.Chart.relation',
                                  'Schanuel.Sheet.Chart.represents',
                                  'Schanuel.Sheet.Chart.same_mean',
                                  'Schanuel.Sheet.Chart.selected_of_analytic',
                                  'Schanuel.Sheet.Chart.step_eq',
                                  'Schanuel.Sheet.Chart.test_entry',
                                  'Schanuel.Sheet.Chart.vanishing',
                                  'Schanuel.Sheet.Chart.view_exists',
                                  'Schanuel.Sheet.Regular.arch',
                                  'Schanuel.Sheet.Regular.formula',
                                  'Schanuel.Sheet.Regular.near',
                                  'Schanuel.Sheet.all_arch',
                                  'Schanuel.Sheet.analytic',
                                  'Schanuel.Sheet.analytic_exclusion',
                                  'Schanuel.Sheet.base_arrow',
                                  'Schanuel.Sheet.base_cut',
                                  'Schanuel.Sheet.clash',
                                  'Schanuel.Sheet.common_frame',
                                  'Schanuel.Sheet.conjugate',
                                  'Schanuel.Sheet.coordinate_match',
                                  'Schanuel.Sheet.count_below',
                                  'Schanuel.Sheet.cut_aff',
                                  'Schanuel.Sheet.cut_commutes',
                                  'Schanuel.Sheet.cut_connection',
                                  'Schanuel.Sheet.cut_extension',
                                  'Schanuel.Sheet.cut_jet',
                                  'Schanuel.Sheet.cut_plane',
                                  'Schanuel.Sheet.cut_transport',
                                  'Schanuel.Sheet.difference',
                                  'Schanuel.Sheet.duality',
                                  'Schanuel.Sheet.evaluation_rank',
                                  'Schanuel.Sheet.excess',
                                  'Schanuel.Sheet.flag_dim',
                                  'Schanuel.Sheet.full_quotient',
                                  'Schanuel.Sheet.gap_project',
                                  'Schanuel.Sheet.graded_cut',
                                  'Schanuel.Sheet.high_minor',
                                  'Schanuel.Sheet.induced_budget',
                                  'Schanuel.Sheet.induced_eq',
                                  'Schanuel.Sheet.length_lt',
                                  'Schanuel.Sheet.matched',
                                  'Schanuel.Sheet.mean_le',
                                  'Schanuel.Sheet.one_sided',
                                  'Schanuel.Sheet.original_sequence',
                                  'Schanuel.Sheet.packet_excess',
                                  'Schanuel.Sheet.rank_control',
                                  'Schanuel.Sheet.rank_spread',
                                  'Schanuel.Sheet.rank_test',
                                  'Schanuel.Sheet.read_back',
                                  'Schanuel.Sheet.reader_exists',
                                  'Schanuel.Sheet.regular_exists',
                                  'Schanuel.Sheet.reindex',
                                  'Schanuel.Sheet.row_arrow',
                                  'Schanuel.Sheet.scheduled',
                                  'Schanuel.Sheet.specialize',
                                  'Schanuel.Sheet.stable',
                                  'Schanuel.Sheet.tail_range',
                                  'Schanuel.Sheet.tests_exist',
                                  'Schanuel.Sheet.uniform',
                                  'Schanuel.Sheet.zero_pattern',
                                  'Schanuel.schanuel_of_differential'},
 'Schanuel.Affine.via_finite': {'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
                                'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge',
                                'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
                                'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
                                'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
                                'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
                                'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
                                'Schanuel.Affine.matched71',
                                'Schanuel.Affine.quotient_budget',
                                'Schanuel.Estimates.sheet_orbits',
                                'Schanuel.FiniteBounds.endpoint',
                                'Schanuel.LocalReduction.counterexample',
                                'Schanuel.LocalReduction.plane',
                                'Schanuel.Logarithms.log_independence',
                                'Schanuel.MovingEnd.both',
                                'Schanuel.MovingEnd.descend',
                                'Schanuel.MovingEnd.differential',
                                'Schanuel.PeriodBasis.minimal_period_of_failure',
                                'Schanuel.Sheet.Chart.all_minors',
                                'Schanuel.Sheet.Chart.approaches',
                                'Schanuel.Sheet.Chart.at_most',
                                'Schanuel.Sheet.Chart.bounded_map',
                                'Schanuel.Sheet.Chart.branch',
                                'Schanuel.Sheet.Chart.budget',
                                'Schanuel.Sheet.Chart.coefficient',
                                'Schanuel.Sheet.Chart.det_mem',
                                'Schanuel.Sheet.Chart.entry',
                                'Schanuel.Sheet.Chart.escape',
                                'Schanuel.Sheet.Chart.every_point',
                                'Schanuel.Sheet.Chart.exclude',
                                'Schanuel.Sheet.Chart.gap',
                                'Schanuel.Sheet.Chart.grows',
                                'Schanuel.Sheet.Chart.inverse',
                                'Schanuel.Sheet.Chart.orbit_plane',
                                'Schanuel.Sheet.Chart.point_le',
                                'Schanuel.Sheet.Chart.same_mean',
                                'Schanuel.Sheet.Chart.test_entry',
                                'Schanuel.Sheet.Chart.vanishing',
                                'Schanuel.Sheet.Regular.arch',
                                'Schanuel.Sheet.Regular.formula',
                                'Schanuel.Sheet.Regular.near',
                                'Schanuel.Sheet.all_arch',
                                'Schanuel.Sheet.base_arrow',
                                'Schanuel.Sheet.base_cut',
                                'Schanuel.Sheet.clash',
                                'Schanuel.Sheet.common_frame',
                                'Schanuel.Sheet.conjugate',
                                'Schanuel.Sheet.coordinate_match',
                                'Schanuel.Sheet.count_below',
                                'Schanuel.Sheet.cut_aff',
                                'Schanuel.Sheet.cut_commutes',
                                'Schanuel.Sheet.cut_connection',
                                'Schanuel.Sheet.cut_extension',
                                'Schanuel.Sheet.cut_jet',
                                'Schanuel.Sheet.cut_plane',
                                'Schanuel.Sheet.cut_transport',
                                'Schanuel.Sheet.difference',
                                'Schanuel.Sheet.duality',
                                'Schanuel.Sheet.evaluation_rank',
                                'Schanuel.Sheet.excess',
                                'Schanuel.Sheet.flag_dim',
                                'Schanuel.Sheet.full_quotient',
                                'Schanuel.Sheet.gap_project',
                                'Schanuel.Sheet.graded_cut',
                                'Schanuel.Sheet.high_minor',
                                'Schanuel.Sheet.induced_budget',
                                'Schanuel.Sheet.induced_eq',
                                'Schanuel.Sheet.length_lt',
                                'Schanuel.Sheet.matched',
                                'Schanuel.Sheet.mean_le',
                                'Schanuel.Sheet.no_moving',
                                'Schanuel.Sheet.one_sided',
                                'Schanuel.Sheet.original_sequence',
                                'Schanuel.Sheet.packet_excess',
                                'Schanuel.Sheet.rank_control',
                                'Schanuel.Sheet.rank_spread',
                                'Schanuel.Sheet.rank_test',
                                'Schanuel.Sheet.read_back',
                                'Schanuel.Sheet.reader_exists',
                                'Schanuel.Sheet.regular_exists',
                                'Schanuel.Sheet.reindex',
                                'Schanuel.Sheet.row_arrow',
                                'Schanuel.Sheet.scheduled',
                                'Schanuel.Sheet.specialize',
                                'Schanuel.Sheet.stable',
                                'Schanuel.Sheet.tail_range',
                                'Schanuel.Sheet.tests_exist',
                                'Schanuel.Sheet.uniform',
                                'Schanuel.Sheet.zero_pattern',
                                'Schanuel.schanuel_of_differential'},
 'Schanuel.Affine.via_single': {'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
                                'OAI.NumberTheory.Transcendence.Schanuel.Approximation.calendar',
                                'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.enough',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.full_count',
                                'OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge',
                                'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
                                'OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates',
                                'OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates',
                                'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
                                'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
                                'OAI.NumberTheory.Transcendence.Schanuel.Specialization.SystemExistence.holds',
                                'Schanuel.Estimates.sheet_orbits',
                                'Schanuel.FiniteBounds.certificate',
                                'Schanuel.FiniteBounds.choose_slope',
                                'Schanuel.LocalReduction.counterexample',
                                'Schanuel.LocalReduction.plane',
                                'Schanuel.Logarithms.log_independence',
                                'Schanuel.MovingEnd.both',
                                'Schanuel.MovingEnd.descend',
                                'Schanuel.MovingEnd.differential',
                                'Schanuel.PeriodBasis.minimal_period_of_failure',
                                'Schanuel.Sheet.clash',
                                'Schanuel.Sheet.common_frame',
                                'Schanuel.Sheet.count_below',
                                'Schanuel.Sheet.cut_connection',
                                'Schanuel.Sheet.cut_extension',
                                'Schanuel.Sheet.cut_jet',
                                'Schanuel.Sheet.cut_plane',
                                'Schanuel.Sheet.flag_dim',
                                'Schanuel.Sheet.gap_project',
                                'Schanuel.Sheet.graded_cut',
                                'Schanuel.Sheet.induced_budget',
                                'Schanuel.Sheet.length_lt',
                                'Schanuel.Sheet.scheduled',
                                'Schanuel.SingleTest.both',
                                'Schanuel.SingleTest.exclude',
                                'Schanuel.SingleTest.obstruction',
                                'Schanuel.SingleTest.statement',
                                'Schanuel.schanuel_of_differential'}})

GOALS=TRACKED | {
    'OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled',
    'Schanuel.Affine.arithmetic_budget',
    'Schanuel.Affine.fixed_budget',
    'Schanuel.AmbientResidues.projected',
    'Schanuel.ConstantPlane.integral',
    'Schanuel.ConstantPlane.orders',
    'Schanuel.Estimates.arithmetic',
    'Schanuel.FunctionFieldResidue.projected_residues',
    'Schanuel.LocalReduction.counterexample',
    'Schanuel.LocalReduction.plane',
    'Schanuel.Logarithms.log_independence',
    'Schanuel.Measurement.of_budget',
}
PAPER_PATHS=SHEET_CORE | {
    'Schanuel.Sheet.Paper.point_agrees',
    'Schanuel.Sheet.Chart.agrees',
    'Schanuel.Sheet.Paper.ambient_iff',
    'Schanuel.Sheet.Paper.ideal_eq',
    'Schanuel.Sheet.LogPlane.marked',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.all_days',
    'Schanuel.Sheet.LogPlane.kummer',
    'Schanuel.Sheet.Paper.coefficient',
    'Schanuel.Sheet.Paper.full',
    'Schanuel.Sheet.Paper.on_family',
    'Schanuel.Sheet.Paper.lift_all',
    'Schanuel.Sheet.Paper.mean_eq',
    'Schanuel.Sheet.Literal.quotient_dim',
    'Schanuel.Sheet.Literal.step_dim',
    'Schanuel.Sheet.Literal.plane_base',
    'Schanuel.Sheet.Chart.mean_eq',
    'Schanuel.Sheet.Chart.every_point',
    'Schanuel.Sheet.original_sequence',
}
SHEET_PATHS.update({
    'Schanuel.Sheet.Paper.Chain.all_points':{
        'Schanuel.Sheet.Paper.from_const',
        'Schanuel.Sheet.Paper.Chain.image_dim',
        'Schanuel.Sheet.Paper.Chain.balance',
        'Schanuel.Sheet.Paper.Chain.constant_width',
        'Schanuel.Sheet.Paper.Chain.mean',
        'Schanuel.Sheet.zero_pattern',
    },
    'Schanuel.Affine.sharp71':{
        'Schanuel.Sheet.Paper.sharpen',
        'Schanuel.Sheet.Paper.Joint',
        'Schanuel.Sheet.Paper.read_mean',
        'Schanuel.Sheet.Paper.read_of_lifts',
        'Schanuel.Sheet.Sharp.dimensions_of_lift',
        'Schanuel.Sheet.Sharp.restrict_iff',
        'Schanuel.Sheet.Paper.on_family',
        'Schanuel.Sheet.Paper.lift_all',
        'Schanuel.Sheet.LogPlane.kummer',
        'Schanuel.Affine.quotient_budget',
        'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
        'Schanuel.Sheet.Sharp.ideal_test',
        'Schanuel.Sheet.Sharp.Taylor.ordinary',
        'Schanuel.Sheet.Sharp.Taylor.times_injective',
        'Schanuel.Sheet.Sharp.Taylor.maps',
        'Schanuel.Sheet.Sharp.one_step',
        'Schanuel.Sheet.Sharp.choose_test',
        'Schanuel.Sheet.Sharp.loss',
        'Schanuel.Sheet.Sharp.telescope',
        'Schanuel.Sheet.Sharp.prescribed',
        'Schanuel.Sheet.Sharp.ordinary_bound',
    },
    'Schanuel.Affine.original71':PAPER_PATHS,
    'Schanuel.Affine.marked71':PAPER_PATHS | {'Schanuel.ReuseReduction.preserve'},
    'Schanuel.Affine.selected71':{
        'OAI.NumberTheory.Transcendence.Schanuel.Approximation.all_days',
        'Schanuel.Sheet.Paper.transfer_exact',
        'Schanuel.Sheet.Paper.from_const',
        'Schanuel.Sheet.Paper.constant_mean',
        'Schanuel.Sheet.Paper.lift_all',
        'Schanuel.Sheet.Paper.mean_eq',
        'Schanuel.Sheet.Chart.all_minors',
        'Schanuel.Sheet.Chart.step_eq',
    },
})
TERMINAL_PATHS={
    'Schanuel.Terminal.exclusion',
    'Schanuel.Terminal.exclude',
    'Schanuel.Terminal.impossible',
    'Schanuel.Terminal.certificate',
    'Schanuel.Terminal.gap',
    'Schanuel.Terminal.price',
    'Schanuel.Terminal.survivors',
    'Schanuel.Direct.differential',
    'Schanuel.Direct.witness',
    'Schanuel.Direct.degree',
    'Schanuel.Direct.saturation',
    'Schanuel.Direct.constants',
    'Schanuel.Direction.descend_plane',
    'Schanuel.ConstantPlane.integral',
    'Schanuel.PrimitiveBridge.outside',
    'Schanuel.Logarithms.moving',
    'Schanuel.LocalReduction.counterexample',
    'Schanuel.FunctionFieldResidue.projected_residues',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.SelectedDiagram.holds',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.measure_selected',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute_selected',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.exists_pair',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.excess',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.half',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize.fraction',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.Sparse.sequence',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.sparse_packets',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.probe',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.section_iAct',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.length_of_section',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.divide_digits',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.divide_bits',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.divide_int',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.lift_bits',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sample_inverse',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.terminal_frame',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.terminal_pair',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.missed_ge',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.step_codim',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Certificate.length_lt',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.dilate',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex.product_le'}
TERMINAL_EXCLUSIONS={
    'Schanuel.SingleTest.both',
    'Schanuel.SingleTest.obstruction',
    'Schanuel.Sheet.scheduled',
    'Schanuel.Sheet.induced_budget',
    'Schanuel.MovingEnd.descend',
    'Schanuel.ReuseReduction.seed',
    'Schanuel.ExactRankLocal.forms_span_top',
    'Schanuel.MinimalRank.exact_rank',
    'Schanuel.Affine.sharp71',
    'Schanuel.Affine.via_single',
    'Schanuel.Affine.proposition71',
    'Schanuel.FiniteBounds.certificate',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.holds',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.SystemExistence.holds',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.measurement_at_rate',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute',
    'OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem.Prime',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.terminal_le',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.layer_cake',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.simultaneous',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.adapt',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.real_mass',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.certificateOfExcess',
    'OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_budget',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.calendar',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.chart_calendar',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.orbit_calendar',
    'OAI.NumberTheory.Transcendence.Schanuel.Approximation.all_days',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.PackingBound.of_estimates',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.optimal_relabel',
    'OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.local_annihilator'}
TERMINAL_ROOTS={'Schanuel.Affine.via_terminal': 'Schanuel.Terminal.statement', 'Schanuel.Affine.terminal_differential': 'Schanuel.Terminal.differential'}
SHEET_PATHS.update({r:TERMINAL_PATHS | {t,'Schanuel.Terminal.differential'} for r,t in TERMINAL_ROOTS.items()})
SHEET_PATHS['Schanuel.Affine.via_terminal'].add('Schanuel.schanuel_of_differential')
TERMINAL_COUNT={'OAI.NumberTheory.Transcendence.Schanuel.Specialization.TerminalSize'+suffix for suffix in ('','.exists_pair','.half','.fraction','.excess')}
# The flat route shares the terminal parameters, selected diagram and frame.
# The strict count, the comparison of profiles and the terminal certificate change.
_BASE='OAI.NumberTheory.Transcendence.Schanuel.'
_FLAT_INTERNAL={'Schanuel.FlatMargin.'+n for n in (
    'entry','strict_half','strict_fraction','flat_margin','gap',
    'flat','tame_flat','price','pull_flat','certificate')}
_HALF={'Schanuel.FlatMargin.half_degree','Schanuel.FlatMargin.half_margin'}
FLAT_AUDITS=_FLAT_INTERNAL | _HALF
_FLAT_REPLACED={'Schanuel.Terminal.'+n for n in (
    'statement','differential','exclusion','exclude','impossible','certificate','price','gap','survivors')}
_FLAT_REPLACED.update(_BASE+'Specialization.TerminalSize.'+n for n in ('half','fraction','excess'))
FLAT_PATHS=(TERMINAL_PATHS-_FLAT_REPLACED) | _FLAT_INTERNAL | {
    'Schanuel.FlatEnd.exclusion','Schanuel.FlatEnd.exclude','Schanuel.FlatEnd.impossible',
    _BASE+'JetBound.Focus.split_momentMap',_BASE+'JetBound.Focus.from_lower',_BASE+'JetBound.transport'}
FLAT_EXCLUSIONS=TERMINAL_EXCLUSIONS | _FLAT_REPLACED | _HALF | {
    'Schanuel.Affine.via_terminal','Schanuel.Affine.terminal_differential',
    _BASE+'JetBound.Focus.pull_graded',_BASE+'JetBound.Focus.center_near',
    _BASE+'JetBound.graded',_BASE+'JetBound.tame_graded'}
FLAT_ROOTS={'Schanuel.Affine.via_flat':'Schanuel.FlatEnd.statement',
            'Schanuel.Affine.flat_differential':'Schanuel.FlatEnd.differential'}
SHEET_PATHS.update({r:FLAT_PATHS | {t,'Schanuel.FlatEnd.differential'} for r,t in FLAT_ROOTS.items()})
SHEET_PATHS['Schanuel.Affine.via_flat'].add('Schanuel.schanuel_of_differential')
# The auxiliary route chooses its own pair at the supplied rate.
AUX_AUDITS={'Schanuel.AuxEstimate.'+n for n in (
    'shell','extra','lower','shells','fraction','Schedule','schedule','boundary','gap','flat_margin')}
AUX_END={'Schanuel.AuxEnd.'+n for n in ('at_pair','exclude','exclusion','statement','differential')}
_AUX_SERVICE={_BASE+'Specialization.'+n for n in ('AtRate.holds','measurement_at_rate','PathDiagram.execute')}
_AUX_REPLACED={'Schanuel.FlatMargin.'+n for n in ('entry','strict_half','strict_fraction','flat_margin','gap')}
_AUX_REPLACED.update('Schanuel.FlatEnd.'+n for n in ('statement','differential','exclude','exclusion'))
_AUX_REPLACED.update({_BASE+'Specialization.SelectedDiagram.holds',_BASE+'Specialization.measure_selected',
                      _BASE+'JetBound.Simplex.product_le'})
_AUX_REPLACED.update(TERMINAL_COUNT)
AUX_PATHS=(FLAT_PATHS-_AUX_REPLACED) | AUX_AUDITS | (AUX_END-{'Schanuel.AuxEnd.statement'}) | _AUX_SERVICE | {
    _BASE+'JetBound.columns',_BASE+'JetBound.slice_count',
    _BASE+'JetBound.Simplex.step',_BASE+'JetBound.Simplex.mono',_BASE+'JetBound.Simplex.pos'}
AUX_EXCLUSIONS=(FLAT_EXCLUSIONS-_AUX_SERVICE-{_BASE+'Specialization.MeasurementSystem.Prime'}) | _AUX_REPLACED | {
    'Schanuel.Affine.via_flat','Schanuel.Affine.flat_differential'}
AUX_ROOTS={'Schanuel.Affine.via_aux':'Schanuel.AuxEnd.statement',
           'Schanuel.Affine.aux_differential':'Schanuel.AuxEnd.differential'}
SHEET_PATHS.update({r:AUX_PATHS | {t} for r,t in AUX_ROOTS.items()})
SHEET_PATHS['Schanuel.Affine.via_aux'].add('Schanuel.schanuel_of_differential')
SIMPLEX="OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex"
SHARP={'Schanuel.Sheet.Sharp.'+n for n in (
    'shift','telescope','total','width_mono','loss','exceeds','choose_test',
    'ordinary_total','ordinary_bound','prescribed')}


def expect(cond,msg):
    if not cond: raise ValueError(msg)
def sha(data):return hashlib.sha256(data).hexdigest()
def manifest(raw):
    pairs=[l.split('  ',1) for l in raw.decode().splitlines()]
    entries={n:h for h,n in pairs}
    expect(len(pairs)==len(entries),'duplicate manifest entries')
    return entries

def explain_failure(z,summary,plan,rows,records):
    """Summarize an unsuccessful run without counting blocked audits as errors."""
    failed=[n for n,r in rows.items() if r['status']=='FAIL']
    blocked=sum(r['status']=='BLOCKED' for r in rows.values())
    # A failed prerequisite, when present, belongs ahead of later diagnostics.
    failed.sort(key=lambda n: (plan[n]['stage']!='arithmetic',n))
    lines=[f"Target {summary['target']}. {len(failed)} failed, {blocked} blocked. See module_status.csv."]
    for n in failed[:3]:
        path='logs/'+n+'.log'
        lines.append(f"[FAIL] {n} (exit {rows[n]['code']}) — {path}")
        if path in z.namelist():
            log=[line for line in z.read(path).decode('utf-8','replace').splitlines()
                 if not re.match(r"^'[^']+' (?:depends on axioms|does not depend on any axioms)",line)]
            errors=[i for i,line in enumerate(log) if re.search(r'\berror(?:\(|:)',line)]
            if errors:
                # Skip long local contexts when the actual goal is far below the header.
                excerpt=set()
                for k,start in enumerate(errors[:3]):
                    stop=errors[k+1] if k+1 < len(errors) else len(log)
                    goal=next((j for j in range(start+1,stop) if log[j].lstrip().startswith('⊢')),None)
                    if goal is not None and goal>start+6:
                        excerpt.update(range(start,start+3))
                        excerpt.update(range(goal,min(goal+18,stop)))
                    else:
                        excerpt.update(range(start,min(start+14,stop)))
                last=None
                for i in sorted(excerpt):
                    if last is not None and i>last+1: lines.append('  ...')
                    lines.append(log[i][:400])
                    last=i
            else:
                lines.extend(line[:400] for line in log[-12:])
        bad=[a for a in records if a['module']==n and a['status']!='PASS']
        for a in bad[:12]:
            flags=sorted(set(a['axioms'])-{'propext','Classical.choice','Quot.sound'})
            detail=' ('+', '.join(flags)+')' if flags else ''
            lines.append(f"  {a['status']}  {a['declaration']}"+detail)
        if len(bad)>12:
            lines.append(f"  {len(bad)-12} other reports in axiom_audit.csv")
    if 'mathdb/error.txt' in z.namelist():
        lines.append('Local MathDB target check failed. '+z.read('mathdb/error.txt').decode('utf-8','replace')[:2200])
    if not failed:
        if summary.get('project_trace_passed') is False:
            lines.append('Project trace failed. See project_trace.txt.')
        if summary.get('dependency_trace_passed') is False:
            lines.append('Dependency trace failed. See dependency_trace.txt.')
        checked=set(summary.get('arithmetic_replays',summary.get('replayed_modules',[])))
        for path in z.namelist():
            if path.startswith('replay/') and path.endswith('.log') and path[7:-4] not in checked:
                lines.append('Unsuccessful kernel replay. See '+path)
                break
        lines.append('See summary.json for the check that stopped this run.')
    return '\n'.join(''.join(c for c in line if c.isprintable() or c=='\t') for line in lines)

def check_comparison(raw,lines,roots,module_count):
    entries=list(csv.DictReader(io.StringIO(raw.decode('utf-8'))))
    expect(len(entries)==len(roots) and {d['root'] for d in entries}==roots,'Missing route comparison')
    for row in entries:
        n,m=int(row['project_declarations']),int(row['project_modules'])
        expect(0<m<=module_count and n>=m,'Invalid project counts')
        report=f"From {row['root']} inspected {n} project declarations in {m} modules. Selected paths found."
        expect(lines.count(report)==1,'Comparison disagrees with trace for '+row['root'])

def verify_mathdb_local(z,s,src):
    expect(s.get('mathdb_local_check') is True and s.get('mathdb_official_check')=='NOT_RUN',
           'Wrong local MathDB check status')
    target=z.read('mathdb/target.lean.txt')
    expect(sha(target)==src['tools/mathdb-target.lean.txt']==
           'dbdd6705b1f6ea3dbc12c02115d2747f117e48f0b8899933dce0c9e9f36ea1ba','MathDB target snapshot')
    expect(z.read('mathdb/local-target.lean.txt')==target.replace(b'import MathDBUtil\n',
           b'import OAI.NumberTheory.Transcendence.Schanuel.Statement\n'), 'Local statement body changed')
    expect(sha(z.read('mathdb/Submission.lean'))==src['Submission.lean'],'Submission source changed')
    for label in ['target','submission','audit']:
        raw=z.read('mathdb/'+label+'.log')
        expect(not re.search(rb'(?m)^.*?:\d+:\d+: error(?:\(|:)',raw),'Lean failure in '+label)
    audit=z.read('mathdb/audit.log').decode('utf-8','replace')
    hits=re.findall(r"^'Submission\.solution'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",audit,re.M)
    expect(len(hits)==1,'Missing or repeated Submission.solution audit')
    used=[a.strip() for a in hits[0].split(',') if a.strip()]
    expect(used==s['mathdb_local_axioms'] and set(used)<=set(s['axiom_policy']),'Submission.solution axiom mismatch')
    for n in ['Submission','OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore']:
        expect(('replaying '+n+'\n').encode() in z.read('mathdb/replay-'+n+'.log'),'MathDB replay '+n)


def verify(file,source=None,target=None,require_replay=False,require_fresh=False):
    with zipfile.ZipFile(file) as z:
        names=z.namelist()
        expect(len(names)==len(set(names)) and z.testzip() is None,'ZIP duplicate or CRC error')
        checks=manifest(z.read('SHA256SUMS'))
        expect(set(checks)==set(names)-{'SHA256SUMS'},'Evidence file list')
        for k,h in checks.items():expect(sha(z.read(k))==h,'Corrupt '+k)
        data=lambda k:json.loads(z.read(k+'.json'))
        s,plan,rows,records=map(data,['summary','plan','modules','audits'])
        expect(s['standalone_proposition71_proved'] is False, 'Standalone scope overstated')
        if s['module_run_status']=='FAIL':
            raise ValueError(explain_failure(z,s,plan,rows,records))
        expect(s['project']=='schanuel' and s['route']=='integrated','Unexpected project or route')
        expect(sha(z.read('source-SHA256SUMS'))==s['manifest_sha256'],'Source manifest identity')
        expect(s['upstream']=='0a7d702ba75db81ba09de7600adeefcd637588c1'
               and s['mathlib']=='d13f23b723b8a846827a245b89c10fc7d3f11612'
               and 'version 4.34.1,' in s['lean'],'Dependency identity')
        expect(s['axiom_policy']==sorted(['propext','Classical.choice','Quot.sound']),'Unexpected axiom policy')
        expect(all(type(r['cached']) is bool for r in rows.values())
               and sum(r['cached'] for r in rows.values())==s['modules_from_cache'],'Cache count')
        if require_fresh:
            expect(s['modules_from_cache']==0,'Expected a clean run without project cache reuse')
        expect(s['module_run_status']=='PASS','Unrecognized module status')
        if target:expect(target==s['target'],'Wrong target')
        if require_replay:
            expect(s['target'] in {'full','arithmetic'} and s.get('replay_requested') is True,
                   'Requested replay is absent')
        src=manifest(z.read('source-SHA256SUMS'))
        expect(sha(z.read('verify_results.py'))==src['tools/verify_results.py'],'Verifier source')
        if source:
            source=Path(source)
            expect((source/'SHA256SUMS').read_bytes()==z.read('source-SHA256SUMS'),'Different source release')
            for n,h in src.items():
                expect(not Path(n).is_absolute() and '..' not in Path(n).parts,n)
                expect(sha((source/n).read_bytes())==h,'Wrong source digest '+n)
        expect(set(plan)==set(rows) and len(rows)==s['modules_passed']==s['modules_total'],'Module count')
        seen={}
        expected={'arithmetic':'TerminalCount','local':'Agreement','logarithms':'Logarithms','estimates':'Estimates',
                  'measurement':'Targets','full':'Finish'}
        expect(expected[s['target']] in plan,'Missing root')
        expect(not any(('OAI.NumberTheory.Transcendence.Schanuel.'+x) in plan for x in
            ['Proof','Reduction','Discrepancy','Ax.Residue','Ax.Tangents','MomentPacking.Cosets']),'Imported upstream conclusion')
        for n,d in plan.items():
            r=rows[n]
            expect(n==d['name']==r['name'] and r['code']==0 and r['status']=='PASS',n)
            expect(r['source']==d['source']==src[d['path']] and r['key']==d['key'],n)
            expect(all(k in rows for k in d['deps']),'Missing dependency of '+n)
            expect(n.split('.')[-1]+'.olean' in r['objects'],n+' missing object digest')
            raw=z.read('logs/'+n+'.log')
            expect(sha(raw)==r['log'],n+' log digest')
            if not n.startswith('OAI.') or n in REVIEWED:
                text=z.read('sources/'+d['path'])
                expect(sha(text)==r['source'],n+' source digest')
                expect(re.findall(r'(?m)^#print axioms (\S+)\s*$',text.decode())==d['audit'],n+' source audit list')
            actual=re.findall(r"^'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw.decode('utf-8','replace'),re.M)
            for a in d['audit']:
                hits=[v for name,v in actual if name==a]
                expect(len(hits)==1 and a not in seen,'Missing or repeated audit '+a)
                used=[x.strip() for x in hits[0].split(',') if x.strip()]
                expect(set(used)<={'propext','Classical.choice','Quot.sound'},'Unapproved axiom '+a)
                seen[a]=(n,used)
        expect(len(seen)==len(records)==s['audits_total']==s['audits_passed'],'Audit count')
        expect(set(seen)=={a['declaration'] for a in records},'Audit coverage')
        for a in records:
            expect(a['status']=='PASS' and seen[a['declaration']]==(a['module'],a['axioms']),a['declaration'])
        expect(s['finite_arithmetic_checked'] and 'Schanuel.FiniteBounds.certificate' in seen,
               'Missing scalar proof')
        expect(s['terminal_count_checked'] and TERMINAL_COUNT<=set(seen) and TERMINAL_COUNT==set(plan['TerminalCount']['audit']),
               'Missing terminal count checks')
        expect(s['sharp_count_checked'] and SHARP<=set(seen) and SHARP<=set(plan['SharpCount']['audit']),
               'Missing sharpening checks')
        expect({k for k,d in plan.items() if d['stage']=='arithmetic'}=={SIMPLEX,'FiniteBounds','SharpCount','TerminalCount'}
               and plan[SIMPLEX]['deps']==[] and plan['FiniteBounds']['deps']==[SIMPLEX] and
               plan['SharpCount']['deps']==['FiniteBounds'] and plan['TerminalCount']['deps']==['FiniteBounds'],
               'Independent arithmetic imported other project modules')
        if s['target']=='arithmetic':
            expect(len(rows)==4 and len(records)==24+len(plan['SharpCount']['audit'])+len(TERMINAL_COUNT) and s['endpoint_proved'] is False and not s['measurement_reduction_checked'],
                   'Short target overclaims')
            expect(s['replay_requested']==('arithmetic_replays' in s),'Finite replay scope')
            if s['replay_requested']:
                expect(len(s['arithmetic_replays'])==len(rows) and set(s['arithmetic_replays'])==set(rows),'Finite replay list')
                for n in rows:
                    expect(('replaying '+module_name(n)+'\n').encode() in z.read('replay/'+n+'.log'),'Finite replay '+n)
        closed=s['target']=='full'
        expect(closed==s['schanuel_formalization_complete']==s['differential_statement_proved']==s['final_theorem_proved']
            and s['independent_manuscript_complete'] is False,'Inconsistent status')
        expect(closed==('Finish' in plan)==('ArithmeticAssembly' in plan)==s['assembly_checked'],'Closure scope')
        expect(all(s[k] is closed for k in ['single_test_proved', 'analytic_identification_checked', 'matched_orbit_checked', 'analytic_mean_checked', 'finite_exclusion_checked', 'analytic_endpoint_proved', 'direct_endpoint_proved', 'marked_period_checked']),'Inconsistent analytic coverage')
        expect(all(s[k] is closed for k in ('original_data71_checked','selected_transfer71_checked',
                   'marked_tuple71_checked','raw_chain71_checked','sharp_conditional71_checked')),'Inconsistent fixed-family or conditional transfer coverage')
        expect(all(s[k] is closed for k in ('terminal_statement_proved','terminal_differential_proved',
                   'terminal_exclusions_checked')) and s['standalone_proposition71_proved'] is False,'Inconsistent terminal scope')
        expect(all(s[k] is closed for k in ('flat_statement_proved','flat_differential_proved',
                   'flat_exclusions_checked','flat_margin_checked','half_margin_checked')),
                   'Inconsistent flat route scope')
        expect(all(s[k] is closed for k in ('aux_statement_proved','aux_differential_proved',
                   'aux_exclusions_checked','aux_estimate_checked')), 'Inconsistent auxiliary route scope')
        if not closed:
            expect(all(s[k] is False for k in ['receiving_mean_checked','conditional_transfer_checked',
                'packet_sequence_checked','fine_sheet_bound_checked']), 'Short target overclaims sheet coverage')
        if closed:
            verify_mathdb_local(z,s,src)
            expect(REVIEWED <= set(rows) and TRACKED <= set(seen),'Arithmetic evidence missing')
            expect('Schanuel.Affine.arithmetic_budget' in seen,'No unconditional budget audit')
            expected_sources={n for n in src if (n.startswith(('Affine/','OAI/')) or n=='ArithmeticAssembly.lean') and n.endswith('.lean')}
            expect(len(plan)==len(expected_sources) and {d['path'] for d in plan.values()}==expected_sources,
                   'Full source manifest coverage')
            expect(len(plan)==1964 and len(records)==967 and
                   sum(n.startswith('OAI.') for n in rows)==s['upstream_modules']==1880 and
                   sum(d['path'].startswith('Affine/') for d in plan.values())==s['local_modules'],
                   'Full source set or audit counts')
            expect(all(d['audit'] for d in plan.values() if d['path'].startswith('Affine/')),
                   'Missing local axiom audits')
            expect(set(s['quotient_trace_paths'])==set(SHEET_PATHS),'Wrong trace selection')
            expect('OAI.NumberTheory.Transcendence.Schanuel.Specialization.SystemExistence.holds' in seen,'No existence audit')
            for suffix in ['schanuel','differential','systems','published_statement','independent_tuple','universal_differentials']:
                expect('Schanuel.Affine.'+suffix in seen,'No final audit '+suffix)
            expect(sha(z.read('TraceProject.lean'))==src['tools/TraceProject.lean'],'Project trace utility')
            lines=z.read('project_trace.txt').decode('utf-8').splitlines()
            check_comparison(z.read('route_comparison.csv'),lines,set(ROOTS)|set(SHEET_PATHS),len(plan))
            expect(FLAT_AUDITS==set(plan['FlatMargin']['audit']) and FLAT_AUDITS<=set(seen),
                   'Missing flat or half-degree audits')
            expect(AUX_AUDITS==set(plan['AuxEstimate']['audit']) and AUX_END==set(plan['AuxEnd']['audit'])
                   and (AUX_AUDITS|AUX_END)<=set(seen), 'Missing auxiliary audits')
            expect(all('Checked auxiliary exclusions for '+r in lines for r in AUX_ROOTS),'Missing auxiliary exclusions')
            expect(all('Checked flat exclusions for '+r in lines for r in FLAT_ROOTS),'Missing flat exclusions')
            expect(all('Checked terminal exclusions for '+r in lines for r in TERMINAL_ROOTS),'Missing terminal exclusions')
            for line in lines:
                if line.split(' -> ',1)[0] in AUX_ROOTS:
                    expect(not AUX_EXCLUSIONS.intersection(line.split(' -> ')), 'Forbidden auxiliary path')
                if line.split(' -> ',1)[0] in FLAT_ROOTS:
                    expect(not FLAT_EXCLUSIONS.intersection(line.split(' -> ')), 'Forbidden flat path')
                if line.split(' -> ',1)[0] in TERMINAL_ROOTS:
                    expect(not TERMINAL_EXCLUSIONS.intersection(line.split(' -> ')), 'Forbidden terminal path')
            expect('Checked selected-point transfer without an integrated rate' in lines,
                   'Missing exclusion of the integrated rate in selected71')
            mods=[x[7:] for x in lines if x.startswith('Module ')]
            expect(s.get('project_trace_passed') and len(mods)==s['project_trace_modules']==len(rows)
                   and set(mods)==set(rows),'Project trace modules')
            for root,field in zip(ROOTS,('project_trace_paths','differential_trace_paths')):
                paths=[x for x in lines if x.startswith(root+' -> ')]
                goals={x.rsplit(' -> ',1)[1] for x in paths}
                expect(len(paths)==s[field]==len(GOALS) and goals==GOALS and
                       any(l.startswith('From '+root+' ') and l.endswith('Selected paths found.') for l in lines),
                       'Project trace paths for '+root)
            expect(s['receiving_mean_checked'] and s['conditional_transfer_checked'] and s['packet_sequence_checked'] and s['fine_sheet_bound_checked'], 'Missing arithmetic checks')
            expect(set.union(*SHEET_PATHS.values()) <= set(seen) and set(SHEET_PATHS)<=set(seen),'Missing route audits')
            for root,want in SHEET_PATHS.items():
                paths=[x for x in lines if x.startswith(root+' -> ')]
                expect({x.rsplit(' -> ',1)[1] for x in paths}==want and
                    len(paths)==s['quotient_trace_paths'][root]==len(want) and
                    ('Checked exclusions for '+root) in lines and
                    any(l.startswith('From '+root+' ') and l.endswith('Selected paths found.') for l in lines),
                    'Missing subquotient trace or exclusion check for '+root)
            expect(s['replay_requested']==('additional_checks' in s),'Replay scope')
        if 'additional_checks' in s:
            expect(s['additional_checks']=='PASS' and s['dependency_trace_passed'],'Optional checks failed')
            expected={n for n in plan if not n.startswith('OAI.') or n in REVIEWED}
            expect(set(s['replayed_modules'])==expected,'Replay module set')
            for n in expected:
                expect(('replaying '+module_name(n)+'\n').encode() in z.read('replay/'+n+'.log'),'Replay '+n)
            trace=z.read('dependency_trace.txt')
            expect(sha(z.read('TraceRoute.lean'))==src['tools/TraceRoute.lean'],'Trace utility')
            for name in GOALS:
                expect(any(line.startswith(b'Schanuel.Affine.schanuel -> ') and line.endswith(b' -> '+name.encode())
                        for line in trace.splitlines()),'No selected dependency path to '+name)
            for k in [b'Selected paths found.',b'Schanuel.FunctionFieldResidue.projected_residues',
                      b'Specialization.AtRate.holds',b'Schanuel.LocalReduction.counterexample']:
                expect(k in trace,'Missing trace evidence')
        print('Verified {} modules and {} axiom reports for {}'.format(len(rows),len(records),s['target']))
        print('INTEGRATED THEOREM: '+('PROVED' if closed else 'NOT ESTABLISHED BY THIS RUN'))
        if closed:
            print('LOCAL MATHDB TARGET: PASS (official MathDB verification is separate)')
            print('AUXILIARY STATEMENT AND DIFFERENTIAL: CHECKED WITH EXCLUSIONS')
            print('FLAT STATEMENT AND DIFFERENTIAL: CHECKED WITH EXCLUSIONS')
            print('TERMINAL STATEMENT AND DIFFERENTIAL: CHECKED WITH EXCLUSIONS')
            print('FIXED FAMILY AND MARKED TUPLE: CHECKED IN INTEGRATED MODEL')
            print('SELECTED-POINT TRANSFER: CHECKED WITH ITS HYPOTHESES')
            if require_replay:
                print('Kernel replay passed for {} modules'.format(len(s['replayed_modules'])))
            print('Project traces passed for {} roots'.format(len(SHEET_PATHS)+len(ROOTS)))
        print('Source manifest SHA-256: '+s['manifest_sha256'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('zip')
    p.add_argument('--source')
    p.add_argument('--target')
    p.add_argument('--require-replay',action='store_true')
    p.add_argument('--require-fresh',action='store_true')
    a=p.parse_args()
    try:
        verify(a.zip,a.source,a.target,a.require_replay,a.require_fresh)
    except (ValueError,zipfile.BadZipFile,KeyError,OSError) as exc:
        p.exit(1,'Verification failed. '+str(exc)+'\n')

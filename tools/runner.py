#!/usr/bin/env python3
"""Staged verifier for Schanuel’s conjecture. Only the full target can close the theorem."""
def module_name(n):
    # Short local names in the evidence tables correspond to Affine.* on disk.
    return n if n.startswith('OAI.') or n == 'ArithmeticAssembly' else 'Affine.' + n

import argparse, concurrent.futures as futures, csv, hashlib, io, json, os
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

import re, shutil, subprocess, sys, tempfile, time, traceback, zipfile
from source import lean_code
import mathdb_check

ROOT=Path(__file__).resolve().parent.parent
PIN='0a7d702ba75db81ba09de7600adeefcd637588c1'
ML='d13f23b723b8a846827a245b89c10fc7d3f11612'
OK={'propext','Classical.choice','Quot.sound'}
IMPS=re.compile(r'(?m)^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)')
AUDIT=re.compile(r"^'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.M)
FORBIDDEN=re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|run_tac|elab|macro|implemented_by)\b')
STAGES={'arithmetic':['SharpCount','TerminalCount'],'local':['Agreement','Consequences'],'logarithms':['Logarithms'],
        'estimates':['Estimates'],'measurement':['Targets'],'full':['Finish']}
CLOSED=set(SHEET_PATHS)|{'Schanuel.Affine.quotient_budget','Schanuel.Affine.schanuel','Schanuel.Affine.differential',
        'Schanuel.Affine.independent_tuple','Schanuel.Affine.universal_differentials',
        'Schanuel.Affine.published_statement','Schanuel.Affine.systems'}
BANNED_MODULES={'OAI.NumberTheory.Transcendence.Schanuel.'+x
    for x in ['Proof','Reduction','Discrepancy','Ax.Residue','Ax.Tangents','MomentPacking.Cosets']}
def log(s): print(s,file=sys.stderr,flush=True)
def need(b,msg):
    if not b: raise ValueError(msg)
def sha(data): return hashlib.sha256(data).hexdigest()
def digest(f):
    h=hashlib.sha256()
    with open(f,'rb') as stream:
        for block in iter(lambda:stream.read(1024*1024),b''):
            h.update(block)
    return h.hexdigest()
def asjson(value): return (json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def verify_sources():
    manifest={}
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        h,n=line.split('  ',1)
        need(n not in manifest and not Path(n).is_absolute() and '..' not in Path(n).parts,n)
        manifest[n]=h
        p=ROOT/n
        need(p.is_file() and not p.is_symlink() and digest(p)==h,'Source digest mismatch '+n)
    return manifest

def graph(manifest):
    found={}
    for folder in ['OAI','Affine','Assembly']:
        files = [ROOT/'ArithmeticAssembly.lean'] if folder == 'Assembly' else sorted((ROOT/folder).rglob('*.lean'))
        for p in files:
            n='.'.join(p.relative_to(ROOT/'Affine' if folder == 'Affine' else ROOT).with_suffix('').parts)
            rel=p.relative_to(ROOT).as_posix()
            need(n not in found and n not in BANNED_MODULES and rel in manifest,rel)
            s=p.read_text()
            audit=[]
            if folder=='Affine' or n=='ArithmeticAssembly' or n in REVIEWED:
                code=lean_code(s)
                need(not FORBIDDEN.search(code),'Unapproved proof token in '+rel)
                need(not re.search(r'\b(?:Conjecture|NoCounterexample|ArithmeticPlane\.NoApproxData)\.holds\b',code),rel)
                audit=re.findall(r'(?m)^#print axioms (\S+)\s*$',code)
                if folder=='Affine': need(audit,'No audits '+rel)
            raw_imports=IMPS.findall(s)
            for m in raw_imports:
                need(m.startswith(('OAI.', 'Affine.', 'Lean.', 'Mathlib.')) or m in ('Lean', 'ArithmeticAssembly'),
                     'Invalid root import '+m+' in '+rel)
            imported=list(dict.fromkeys(m[7:] if m.startswith('Affine.') else m for m in raw_imports))
            found[n]=dict(name=n,path=rel,source=manifest[rel],imports=imported,audit=audit)
    names=[a for item in found.values() for a in item['audit']]
    need(len(names)==len(set(names)) and CLOSED<=set(found['Finish']['audit']),'Audit plan mismatch')
    for n,item in found.items():
        for m in item['imports']:
            need(m in found or m=='Lean' or m.startswith(('Lean.','Mathlib.')),f'{n} imports missing {m}')
        item['deps']=[m for m in item['imports'] if m in found]
    ordered={}
    visiting=set()
    def visit(n,phase):
        if n in ordered: return
        need(n not in visiting,'Import cycle at '+n)
        visiting.add(n)
        r=found[n]
        for m in r['deps']: visit(m,phase)
        r['stage']=phase
        ordered[n]=r
        visiting.remove(n)
    for stage,roots in STAGES.items():
        for n in roots: visit(n,stage)
    need(set(ordered)==set(found),'Extraneous modules '+str(sorted(set(found)-set(ordered))[:5]))
    return ordered

def parse(n,text,expected):
    names={}
    for key,v in AUDIT.findall(text):
        need(key not in names,'Duplicate axiom output for '+key)
        names[key]=[a.strip() for a in v.split(',') if a.strip()]
    return [dict(module=n,declaration=k,status=('MISSING' if k not in names else
        'REJECTED' if set(names[k])-OK else 'PASS'),axioms=names.get(k,[])) for k in expected]

def check_main_trace_plan(project, route):
    """Reject missing, repeated or conditional main targets before compiling the proof."""
    for name, text, binder in [('TraceProject', project, 'let mut keys := ['),
                               ('TraceRoute', route, 'let keys := [')]:
        body = text.partition(binder)[2]
        literal, close, rest = body.partition(']')
        keys = re.findall(r'"([^"]+)"', literal)
        need(close and len(keys) == len(GOALS) and set(keys) == GOALS
             and rest.lstrip().startswith('if seen.contains '),
             name+' must request all '+str(len(GOALS))+' main targets unconditionally')

def test(plan):
    sample="'a' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'b' does not depend on any axioms\n'c' depends on axioms: [sorryAx]\n"
    need([r['status'] for r in parse('X',sample,['a','b','c','d'])]==['PASS','PASS','REJECTED','MISSING'],'Axiom self-test')
    need(not FORBIDDEN.search(lean_code('/- sorry /- axiom -/ -/ theorem ok : True := by trivial')),'Comment parser')
    need(FORBIDDEN.search(lean_code('theorem bad : False := by sorry')),'Placeholder parser')
    need(REVIEWED <= set(plan),'Missing reviewed module')
    names={x for d in plan.values() for x in d['audit']}
    anchors={n[7:] if n.startswith('Affine.') else n for n in IMPS.findall((ROOT/'tools/TraceRoute.lean').read_text()) if not n.startswith('Lean.')}
    need(len(anchors)==46 and anchors <= set(plan) and 'Finish' in anchors,'Unexpected route import')
    need(len(GOALS)==89 and len(REVIEWED)==49,'Unexpected trace configuration')
    declared={line.split('  ',1)[1] for line in (ROOT/'SHA256SUMS').read_text().splitlines()}
    lean_files={p for p in declared if (p.startswith(('Affine/','OAI/')) or p=='ArithmeticAssembly.lean') and p.endswith('.lean')}
    need(lean_files=={d['path'] for d in plan.values()},'Plan differs from source manifest')
    mathlib={m for d in plan.values() for m in d['imports'] if m.startswith('Mathlib.')}
    missing=mathlib-set((ROOT/'tools/mathlib-modules.txt').read_text().split())
    need(not missing,'Missing Mathlib downloads '+str(sorted(missing)))
    trace=(ROOT/'tools/TraceProject.lean').read_text()
    check_main_trace_plan(trace, (ROOT/'tools/TraceRoute.lean').read_text())
    roots=re.findall(r'`([\w.]+)',trace.split('let roots := [',1)[1].split(']',1)[0])
    need(set(roots)==set(ROOTS)|set(SHEET_PATHS) and len(roots)==len(set(roots)),
         'Wrong project trace roots')
    for root,wanted in SHEET_PATHS.items():
        body=trace.rsplit('if root == `'+root+' then',1)[1].split('keys := [',1)[1].split(']',1)[0]
        targets=re.findall(r'"([^"]+)"',body)
        need(len(targets)==len(wanted) and set(targets)==wanted,'Trace plan differs for '+root)
    block=trace.split('    if root == `Schanuel.Affine.via_terminal || root == `Schanuel.Affine.terminal_differential then',1)[1]
    forbidden=re.findall(r'"([^"]+)"',block.split('for name in [',1)[1].split(']',1)[0])
    need(set(forbidden)==TERMINAL_EXCLUSIONS and not TERMINAL_EXCLUSIONS & TERMINAL_PATHS,'Wrong terminal exclusions')
    block=trace.split('    if root == `Schanuel.Affine.via_flat || root == `Schanuel.Affine.flat_differential then',1)[1]
    forbidden=re.findall(r'"([^"]+)"',block.split('for name in [',1)[1].split(']',1)[0])
    need(set(forbidden)==FLAT_EXCLUSIONS and len(forbidden)==len(FLAT_EXCLUSIONS),'Wrong flat exclusions')
    need(all(not SHEET_PATHS[r] & FLAT_EXCLUSIONS for r in FLAT_ROOTS),'Conflicting flat dependencies')
    need(FLAT_AUDITS==set(plan['FlatMargin']['audit']),'Flat margin audit mismatch')
    need(plan['FlatMargin']['deps']==['TerminalPrice'] and
         set(plan['FlatEnd']['deps'])==(set(plan['Terminal']['deps'])-{'TerminalPrice'})|{'FlatMargin'},
         'Wrong flat modules')
    block=trace.split('    if root == `Schanuel.Affine.via_aux || root == `Schanuel.Affine.aux_differential then',1)[1]
    forbidden=re.findall(r'"([^"]+)"',block.split('for name in [',1)[1].split(']',1)[0])
    need(set(forbidden)==AUX_EXCLUSIONS and len(forbidden)==len(AUX_EXCLUSIONS),'Wrong auxiliary exclusions')
    need(all(not SHEET_PATHS[r] & AUX_EXCLUSIONS for r in AUX_ROOTS),'Conflicting auxiliary dependencies')
    need(AUX_AUDITS==set(plan['AuxEstimate']['audit']) and AUX_END==set(plan['AuxEnd']['audit']),
         'Auxiliary audit mismatch')
    need(plan['AuxEstimate']['deps']==['FlatMargin'] and set(plan['AuxEnd']['deps'])=={'FlatEnd','AuxEstimate'},
         'Wrong auxiliary modules')
    need(TERMINAL_COUNT==set(plan['TerminalCount']['audit']),'Terminal count audit mismatch')
    sample=b'Module A\nModule B\nModule C\nCounts A 2 0 0\nCounts B 0 4 0\nCounts C 0 0 3\nTotals 6 7\n'
    csv_data,counts=direct_counts(sample,{'A','B'},{'B','C'},('terminal_only','flat_only'))
    need(counts==(2,4,3) and csv_data.startswith(b'module,terminal_only,shared,flat_only'),'Direct comparison')
    need(len(names)==967 and len(plan)==1957,'Wrong number of modules or axiom reports')
    need(set.union(*SHEET_PATHS.values()) <= names,'Missing quotient audit')
    need(TRACKED <= names,'Missing arithmetic or local audit')
    need({n for n,d in plan.items() if d['stage']=='arithmetic'}=={SIMPLEX,'FiniteBounds','SharpCount','TerminalCount'},
         'Arithmetic must stay independent of the large project import graph')
    need(plan[SIMPLEX]['deps']==[] and plan['FiniteBounds']['deps']==[SIMPLEX] and
         plan['SharpCount']['deps']==['FiniteBounds'] and plan['TerminalCount']['deps']==['FiniteBounds'],
         'Arithmetic import mismatch')
    need('Schanuel.FiniteBounds.certificate' in plan['FiniteBounds']['audit'],'Missing finite test')
    need(SHARP<=set(plan['SharpCount']['audit']),'Missing sharpening audit')
    direct={'AuxEnd','FlatEnd','Terminal','ArithmeticAssembly','Targets','SingleTest','AnalyticComparison','SharpFamily'}
    need(set(plan['Finish']['deps']) in (direct,direct|{'SharpCount'}),'Invalid final inputs')
    need(sum(n.startswith('OAI.') for n in plan)==1873,'Unexpected upstream source count')
    for phase in STAGES:
        rs=[r for r in plan.values() if r['stage']==phase]
        log(f"{phase}: {len(rs)} modules, {sum(len(r['audit']) for r in rs)} audits")
    log(f"Total: {len(plan)} modules, {len(names)} audits, {len(roots)} project traces")

def env(root,out):
    libs=[root/'mathlib']+sorted((root/'mathlib/.lake/packages').glob('*'))
    e=os.environ.copy()
    e['PATH']=str(root/'lean/bin')+os.pathsep+e['PATH']
    e['LEAN_PATH']=os.pathsep.join([str(out),*(str(p/'.lake/build/lib/lean') for p in libs)])
    e.pop('LEAN_SRC_PATH',None)
    e.pop('LEAN_SYSROOT',None)
    return e

def objects(o):
    # include the sidecars used by the module system and by tactics
    files=[o,o.with_suffix('.ir'),Path(str(o)+'.private'),Path(str(o)+'.server')]
    return {f.name:digest(f) for f in files if f.is_file()}

def preflight(opts,plan):
    obj=opts.cache/'lib'
    obj.mkdir(parents=True,exist_ok=True)
    e=env(opts.tools,obj)
    version=subprocess.check_output(['lean','--version'],env=e,text=True).strip()
    need('version 4.34.1,' in version,'Unexpected Lean '+version)
    log(version)
    stages=list(STAGES)[:list(STAGES).index(opts.target)+1]
    selected={n:d for n,d in plan.items() if d['stage'] in stages}
    compiler=sha((version+ML+digest(ROOT/'tools/downloads.sha256')).encode())
    for item in selected.values():
        outputs=[selected[m]['key'] for m in item['deps']]
        item['key']=sha(asjson([compiler,item['name'],item['source'],outputs]))
    return selected,e,version

def store_record(cache,n,record,raw):
    directory=cache/'records'
    directory.mkdir(exist_ok=True,parents=True)
    (directory/(n+'.log')).write_bytes(raw)
    tmp=directory/(n+'.tmp')
    tmp.write_bytes(asjson(record))
    tmp.replace(directory/(n+'.json'))

def compile_one(opts,e,item,tries=0):
    n=item['name']
    folder=item['path'].split('/')[0]
    library=opts.cache/'lib'
    obj=library/(module_name(n).replace('.','/')+'.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    rec=opts.cache/'records'/(n+'.json')
    lp=rec.with_suffix('.log')
    if n.startswith('OAI.') and rec.exists() and obj.is_file() and lp.is_file():
        try:
            meta=json.loads(rec.read_bytes())
            if (meta['name']==n and meta['code']==0 and meta['key']==item['key']
                and meta['source']==item['source'] and meta['objects']==objects(obj)
                and digest(lp)==meta['log'] and obj.name in meta['objects']):
                raw=lp.read_bytes()
                checked=parse(n,raw.decode('utf-8','replace'),item['audit'])
                if all(t['status']=='PASS' for t in checked):
                    return dict(meta,cached=True),raw,checked
        except (ValueError,KeyError,OSError): pass
    rec.unlink(missing_ok=True)
    cmd=['lean','-j'+str(opts.threads if not tries else 1)]
    if folder!='Affine': cmd.append('-DautoImplicit=false')
    if tries: cmd.append('-DElab.async=false')
    if opts.memory: cmd.append(f'-M{opts.memory}')
    cmd+=['--root=.','-o',str(obj),item['path']]
    start=time.monotonic()
    try:
        p=subprocess.run(cmd,cwd=ROOT,env=e,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         timeout=opts.timeout or None)
        returncode,raw=p.returncode,p.stdout
    except subprocess.TimeoutExpired as exc:
        returncode,raw=124,(exc.stdout or b'')+b'\nLean process timed out\n'
    text=raw.decode('utf-8','replace')
    audits=parse(n,text,item['audit'])
    failed=(returncode!=0 or not obj.exists() or any(row['status']!='PASS' for row in audits)
            or bool(re.search(r"declaration uses ['`]sorry|^\S+:\d+:\d+: error(?:\(|:)",text,re.M)))
    meta=dict(name=n,source=item['source'],key=item['key'],cmd=cmd,seconds=round(time.monotonic()-start,3),
              code=returncode if returncode else int(failed),objects=(objects(obj) if not failed else {}),
              log=sha(raw),cached=False,attempt=tries+1)
    if not failed and n.startswith('OAI.'): store_record(opts.cache,n,meta,raw)
    return meta,raw,audits
def run(opts,selected,env):
    rows, logs, reports = {}, {}, []
    jobs={}
    done=set()
    start=time.monotonic()
    attempts={}
    def record(n,result):
        meta,raw,audits=result
        rows[n]=meta
        logs[n]=raw
        reports.extend(audits)
        if meta['code']==0: done.add(n)
        if not n.startswith('OAI.') or len(rows)%40==0 or meta['code']:
            flag='FAIL' if meta['code'] else 'PASS'
            log(f"[{flag}] {len(done)}/{len(selected)} {n} ({meta['seconds']}s)")
        if meta['code']: log(raw.decode('utf-8','replace')[:1800])

    heavy={'OAI.NumberTheory.Transcendence.Geo.'+m for m in ('Log.DR','Topos.Rpush')}
    with futures.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        for phase in STAGES:
            if not any(r['stage']==phase for r in selected.values()):continue
            log('Checking '+phase)
            pending={n:r for n,r in selected.items() if r['stage']==phase}
            while pending or jobs:
                for n in list(pending):
                    if len(jobs)>=opts.jobs or not heavy.isdisjoint(jobs.values()):break
                    item=pending[n]
                    if all(i in done for i in item['deps']):
                        if n in heavy and jobs: break
                        pending.pop(n)
                        jobs[pool.submit(compile_one,opts,env,item)]=n
                if not jobs:break
                finished,_=futures.wait(jobs,return_when=futures.FIRST_COMPLETED)
                for job in finished:
                    n=jobs.pop(job)
                    result=job.result()
                    if result[0]['code'] in [-9,137,124] or (result[0]['code'] and b'excessive memory' in result[1]):
                        attempts[n]=result
                        log(f'Retrying {n} separately after resource error')
                    else: record(n,result)
                if attempts and not jobs:
                    for n,result in attempts.items():
                        meta,raw,audits=compile_one(opts,env,selected[n],1)
                        meta['initial_code']=result[0]['code']
                        record(n,(meta,raw,audits))
                    attempts={}
            if pending or any(r['code'] for r in rows.values()):
                if not opts.keep_going:
                    break
                log(f'After {phase}, continuing only where all imported prerequisites passed.')
    for n,r in selected.items():
        if n not in rows:
            rows[n]=dict(name=n,source=r['source'],code=None,cached=False,seconds=0)
            reports.extend(parse(n,'',r['audit']))
    return rows,logs,reports,round(time.monotonic()-start,2)

def summary(target,selected,rows,reports,version,seconds):
    done={n for n,v in rows.items() if v['code']==0}
    passed={r['declaration'] for r in reports if r['status']=='PASS'}
    expected={n for item in selected.values() for n in item['audit']}
    ok=(done==set(selected) and expected==passed and len(reports)==len(expected))
    closed=bool(ok and target=='full' and 'Finish' in done and CLOSED<=passed)
    return dict(project='schanuel',manifest_sha256=digest(ROOT/'SHA256SUMS'),route='integrated',target=target,
        module_run_status='PASS' if ok else 'FAIL',lean=version,mathlib=ML,upstream=PIN,
        modules_total=len(selected),modules_passed=len(done),
        upstream_modules=sum(n.startswith('OAI.') for n in done),
        local_modules=sum(n in done and r['path'].startswith('Affine/') for n,r in selected.items()),
        assembly_checked='ArithmeticAssembly' in done,
        modules_from_cache=sum(r.get('cached',False) for r in rows.values()),
        modules_blocked=sum(r['code'] is None for r in rows.values()),
        audits_total=len(expected),audits_passed=len(passed),axiom_policy=sorted(OK),
        finite_arithmetic_checked='Schanuel.FiniteBounds.certificate' in passed and 'FiniteBounds' in done,
        terminal_count_checked=TERMINAL_COUNT<=passed and 'TerminalCount' in done,
        sharp_count_checked=SHARP<=passed and 'SharpCount' in done,
        endpoint_proved='Schanuel.Logarithms.endpoint' in passed and 'Logarithms' in done,
        measurement_reduction_checked='Targets' in done and 'Schanuel.FromSystems.schanuel' in passed,
        final_theorem_proved=closed,differential_statement_proved=closed,
        schanuel_formalization_complete=closed,independent_manuscript_complete=False,
        standalone_proposition71_proved=False,receiving_mean_checked=False,conditional_transfer_checked=False,packet_sequence_checked=False,fine_sheet_bound_checked=False,
        single_test_proved=False,analytic_identification_checked=False,matched_orbit_checked=False,analytic_mean_checked=False,finite_exclusion_checked=False,analytic_endpoint_proved=False,direct_endpoint_proved=False,marked_period_checked=False,
        original_data71_checked=False,selected_transfer71_checked=False,marked_tuple71_checked=False,raw_chain71_checked=False,sharp_conditional71_checked=False,
        terminal_statement_proved=False,terminal_differential_proved=False,terminal_exclusions_checked=False,
        flat_statement_proved=False,flat_differential_proved=False,flat_exclusions_checked=False,
        flat_margin_checked=False,half_margin_checked=False,
        aux_statement_proved=False,aux_differential_proved=False,
        aux_exclusions_checked=False,aux_estimate_checked=False,
        elapsed_seconds=seconds,
        meaning='Completion refers to the integrated proof using OpenAI inputs. The flat route uses a constant dormant degree and one terminal codimension at the same parameters. The auxiliary estimate uses a smaller cutoff and a dimension-independent multiplier condition. The half-degree lemmas are separate. The fixed-family bound, the conditional selected-point transfer and the marked-tuple reduction have separate traces. The sharp bound requires the joint local-ideal identification. The checks cover the integrated Lean statements. They do not certify the entire article or a standalone formulation of Proposition 7.1. Short targets cannot set final_theorem_proved.')

def trace_sizes(lines):
    sizes={}
    for line in lines:
        match=re.fullmatch(r'From (\S+) inspected (\d+) project declarations in (\d+) modules\. Selected paths found\.',line)
        if match:
            root,n,m=match.groups()
            if root in sizes or not int(n)>=int(m)>0: return {}
            sizes[root]=(int(n),int(m))
    return sizes

def table(rows,cols):
    s=io.StringIO(newline='')
    w=csv.DictWriter(s,fieldnames=cols,extrasaction='ignore')
    w.writeheader()
    for row in rows:
        w.writerow({k:' '.join(v) if isinstance(v,list) else v for k,v in row.items() if k in cols})
    return s.getvalue().encode()

def imports_of(selected,root):
    used=set()
    todo=[root]
    while todo:
        n=todo.pop()
        if n in used: continue
        used.add(n)
        todo.extend(selected[n]['deps'])
    return used

def import_status(selected,rows,reports):
    """Count compiled source imports for diagnostics, independently of proof traces."""
    out=[]
    for root in ('AuxEnd','FlatEnd','Terminal','SingleTest','Finish'):
        if root not in selected: continue
        used=imports_of(selected,root)
        audits=[r for r in reports if r['module'] in used]
        out.append(dict(root=root,modules=len(used),
                        modules_passed=sum(rows[n]['code']==0 for n in used),
                        modules_failed=sum(rows[n]['code'] not in (0,None) for n in used),
                        modules_blocked=sum(rows[n]['code'] is None for n in used),
                        audits=len(audits),audits_passed=sum(a['status']=='PASS' for a in audits)))
    return table(out,['root','modules','modules_passed','modules_failed','modules_blocked',
                      'audits','audits_passed'])

def direct_counts(raw,first,second,labels=('single_only','terminal_only')):
    """Check per-module declaration counts from the two compiled statement roots."""
    lines=raw.decode('utf-8').splitlines()
    modules=[line[7:] for line in lines if line.startswith('Module ')]
    need(set(modules)==first|second and len(modules)==len(set(modules)),
         'Direct trace has the wrong set of loaded modules')
    counts={}
    for line in lines:
        if not line.startswith('Counts '): continue
        _,m,a,b,c=line.split()
        need(m not in counts and m in modules,'Unknown or repeated module '+m)
        x,y,z=int(a),int(b),int(c)
        need(min(x,y,z)>=0 and (m in first or x+y==0) and (m in second or y+z==0),
             'Invalid declaration counts in '+m)
        counts[m]=(x,y,z)
    need(set(counts)==set(modules),'Direct trace missing counts')
    left,both,right=map(sum,zip(*counts.values()))
    totals=[l for l in lines if l.startswith('Totals ')]
    need(totals==[f'Totals {left+both} {right+both}'] and left+both>0 and right+both>0,
         'Direct declaration totals disagree')
    col_a,col_b=labels
    rows=[{'module':m,col_a:x,'shared':y,col_b:z} for m,(x,y,z) in sorted(counts.items())]
    return table(rows,['module',col_a,'shared',col_b]),(left,both,right)

def compare_statements(selected,rows,e,data):
    """Independent size diagnostics. These comparisons cannot alter certification flags."""
    for a,b,prefix,args,labels in [
            ('SingleTest','Terminal','direct',[],('single_only','terminal_only')),
            ('Terminal','FlatEnd','flat',['flat'],('terminal_only','flat_only')),
            ('Terminal','AuxEnd','aux',['aux'],('terminal_only','aux_only'))]:
        first,second=imports_of(selected,a),imports_of(selected,b)
        if any(rows[n]['code']!=0 for n in first|second): continue
        log(f'Comparing {a} and {b} in the compiled objects')
        data['diagnostics/TraceDirect.lean']=(ROOT/'tools/TraceDirect.lean').read_bytes()
        try:
            proc=subprocess.run(['lean','-j1','--run','tools/TraceDirect.lean',*args],env=e,cwd=ROOT,
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            data[f'diagnostics/{prefix}_trace.txt']=proc.stdout
            need(proc.returncode==0,'Direct reader exited with code '+str(proc.returncode))
            csv_bytes,(left,both,right)=direct_counts(proc.stdout,first,second,labels)
            data[f'diagnostics/{prefix}_comparison.csv']=csv_bytes
            log(f'Direct project declarations: {a} only {left}, shared {both}, {b} only {right}')
        except (OSError,ValueError) as exc:
            data[f'diagnostics/{prefix}_error.txt']=(str(exc)+'\n').encode()
            log(f'Size diagnostic unavailable. See diagnostics/{prefix}_error.txt and the trace.')

def write_zip(out,data):
    data['SHA256SUMS']=''.join(sha(b)+'  '+k+'\n' for k,b in sorted(data.items())).encode()
    with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for k,v in sorted(data.items()): z.writestr(k,v)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--tools',type=Path,default=Path('/opt/schanuel'))
    p.add_argument('--cache',type=Path,default=Path('/cache'))
    p.add_argument('--target',choices=STAGES,default='full')
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--threads',type=int,default=2)
    p.add_argument('--memory',type=int,default=0)
    p.add_argument('--timeout',type=int,default=0)
    p.add_argument('--output',type=Path)
    p.add_argument('--self-test',action='store_true')
    p.add_argument('--keep-going',action='store_true',
                   help='Check independent later modules after a failure. The run still fails.')
    p.add_argument('--recheck',action='store_true',help='Replay the finite modules for arithmetic, or selected modules and a second trace for full')
    opts=p.parse_args()
    need(opts.jobs>0 and opts.threads>0 and opts.memory>=0 and opts.timeout>=0,'Invalid resource setting')
    opts.cache=opts.cache.resolve()
    opts.tools=opts.tools.resolve()
    plan=graph(verify_sources())
    test(plan)
    branch_sources=mathdb_check.preflight()
    need(branch_sources == {'Submission'} | {module_name(n) for n in imports_of(plan, 'AuxEnd')},
         'MathDB dependency set differs from the proof plan')
    log('MathDB layout passed for Submission.lean and 1896 supporting modules')
    if opts.self_test:
        log('Source integrity, dependency graph and negative tests passed')
        return 0
    selected,e,version=preflight(opts,plan)
    log('Selected '+str(len(selected))+' modules of '+str(len(plan)))
    rows,logs,reports,seconds=run(opts,selected,e)
    stats=summary(opts.target,selected,rows,reports,version,seconds)
    stats["keep_going"]=opts.keep_going
    for n,v in rows.items():
        v.update(stage=selected[n]['stage'],path=selected[n]['path'])
        v['status']='BLOCKED' if v['code'] is None else ('PASS' if v['code']==0 else 'FAIL')
    stats['warning_count']=sum(len(re.findall(rb'(?m)^.*?:\d+:\d+: warning(?:\(|:)',b)) for b in logs.values())
    data={'summary.json':asjson(stats),'modules.json':asjson(rows),'audits.json':asjson(reports),
          'plan.json':asjson(selected),'source-SHA256SUMS':(ROOT/'SHA256SUMS').read_bytes(),
          'module_status.csv':table([rows[n] for n in selected],['name','path','stage','status','code','seconds','cached','source','log']),
          'axiom_audit.csv':table(reports,['module','declaration','status','axioms']),
          'verify_results.py':(ROOT/'tools/verify_results.py').read_bytes(),
          'README.md':(ROOT/'tools/results.md').read_bytes()}
    if opts.target=='full': data['import_status.csv']=import_status(selected,rows,reports)
    for n,b in logs.items(): data['logs/'+n+'.log']=b
    for n,d in selected.items():
        if not n.startswith('OAI.') or n in REVIEWED: data['sources/'+d['path']]=(ROOT/d['path']).read_bytes()
    data['upstream/LICENSE']=(ROOT/'upstream/LICENSE').read_bytes()
    data['upstream/ORIGIN.md']=(ROOT/'upstream/ORIGIN.md').read_bytes()
    if opts.target=='arithmetic':
        stats['replay_requested']=opts.recheck
        if opts.recheck and stats['module_run_status']=='PASS':
            checked=[]
            for n in reversed(selected):
                proc=subprocess.run(['leanchecker','-v',module_name(n)],env=e,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                data['replay/'+n+'.log']=proc.stdout
                if proc.returncode!=0 or ('replaying '+module_name(n)+'\n').encode() not in proc.stdout:
                    log('Replay failure '+n)
                    stats.update(module_run_status='FAIL',finite_arithmetic_checked=False,sharp_count_checked=False,terminal_count_checked=False)
                    break
                log('[REPLAY] '+n)
                checked.append(n)
            stats['arithmetic_replays']=checked
        data['summary.json']=asjson(stats)
    if stats['final_theorem_proved']:
        log('Tracing proof dependencies in project objects')
        proc=subprocess.run(['lean','-j1','--run','tools/TraceProject.lean'],env=e,cwd=ROOT,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        data['project_trace.txt']=proc.stdout
        data['TraceProject.lean']=(ROOT/'tools/TraceProject.lean').read_bytes()
        lines=proc.stdout.decode('utf-8','replace').splitlines()
        modules=[l[7:] for l in lines if l.startswith('Module ')]
        want={**dict.fromkeys(ROOTS,GOALS),**SHEET_PATHS}
        paths={r:[x for x in lines if x.startswith(r+' -> ')] for r in want}
        sizes=trace_sizes(lines)
        comparison=[dict(root=r,project_declarations=n,project_modules=m) for r,(n,m) in sizes.items()]
        data['route_comparison.csv']=table(comparison,['root','project_declarations','project_modules'])
        okay=(set(sizes)==set(want) and proc.returncode==0 and len(modules)==len(selected) and set(modules)==set(selected)
              and all(len(paths[r])==len(goals) and {x.rsplit(' -> ',1)[1] for x in paths[r]}==goals
                      for r,goals in want.items())
              and all('Checked exclusions for '+root in lines for root in SHEET_PATHS)
              and all('Checked terminal exclusions for '+root in lines for root in TERMINAL_ROOTS)
              and all('Checked flat exclusions for '+root in lines for root in FLAT_ROOTS)
              and all(not FLAT_EXCLUSIONS.intersection(line.split(' -> '))
                      for root in FLAT_ROOTS for line in paths[root])
              and all('Checked auxiliary exclusions for '+root in lines for root in AUX_ROOTS)
              and all(not AUX_EXCLUSIONS.intersection(line.split(' -> '))
                      for root in AUX_ROOTS for line in paths[root])
              and 'Checked selected-point transfer without an integrated rate' in lines
              and proc.stdout.count(b'Selected paths found.')==len(want))
        stats.update(project_trace_passed=okay,project_trace_paths=len(paths[ROOTS[0]]),
                     differential_trace_paths=len(paths[ROOTS[1]]),project_trace_modules=len(modules),
                     receiving_mean_checked=okay,conditional_transfer_checked=okay,packet_sequence_checked=okay,fine_sheet_bound_checked=okay,
        single_test_proved=okay,analytic_identification_checked=okay,matched_orbit_checked=okay,analytic_mean_checked=okay,finite_exclusion_checked=okay,analytic_endpoint_proved=okay,direct_endpoint_proved=okay,marked_period_checked=okay,
                     original_data71_checked=okay,selected_transfer71_checked=okay,marked_tuple71_checked=okay,
                     raw_chain71_checked=okay,sharp_conditional71_checked=okay,
                     terminal_statement_proved=okay,terminal_differential_proved=okay,terminal_exclusions_checked=okay,
                     flat_statement_proved=okay,flat_differential_proved=okay,flat_exclusions_checked=okay,
                     flat_margin_checked=okay,half_margin_checked=okay,
                     aux_statement_proved=okay,aux_differential_proved=okay,
                     aux_exclusions_checked=okay,aux_estimate_checked=okay,
                     quotient_trace_paths={r:len(paths[r]) for r in SHEET_PATHS},
                     replay_requested=opts.recheck)
        if not okay:
            stats.update(module_run_status='FAIL',final_theorem_proved=False,differential_statement_proved=False,
                         terminal_statement_proved=False,terminal_differential_proved=False,terminal_exclusions_checked=False,
                         flat_statement_proved=False,flat_differential_proved=False,flat_exclusions_checked=False,
                         flat_margin_checked=False,half_margin_checked=False,
                         aux_statement_proved=False,aux_differential_proved=False,
                         aux_exclusions_checked=False,aux_estimate_checked=False,
                         schanuel_formalization_complete=False)
            log('Project trace failed. See project_trace.txt')
            log(proc.stdout.decode('utf-8','replace')[-1500:])
        else:
            log(f'All {len(want)} project traces passed, including the exclusion checks')
            for root in [ROOTS[0],'Schanuel.Affine.via_single',*TERMINAL_ROOTS,*FLAT_ROOTS,*AUX_ROOTS]:
                n,m=sizes[root]
                log(f'{root} reaches {n} project declarations in {m} modules')
        data['summary.json']=asjson(stats)
    if opts.recheck and stats['final_theorem_proved']:
        checked=[]
        okay=True
        for n in reversed(selected):
            if n.startswith('OAI.') and n not in REVIEWED:continue
            proc=subprocess.run(['leanchecker','-v',module_name(n)],env=e,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            data['replay/'+n+'.log']=proc.stdout
            if proc.returncode!=0 or ('replaying '+module_name(n)+'\n').encode() not in proc.stdout:
                log('Replay failure '+n)
                okay=False
                break
            log('[REPLAY] '+n)
            checked.append(n)
        proc=subprocess.run(['lean','-j2','tools/TraceRoute.lean'],env=e,cwd=ROOT,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        data['dependency_trace.txt']=proc.stdout
        data['TraceRoute.lean']=(ROOT/'tools/TraceRoute.lean').read_bytes()
        paths=[x for x in proc.stdout.decode('utf-8','replace').splitlines() if x.startswith(ROOTS[0]+' -> ')]
        stats['dependency_trace_passed']=bool(proc.returncode==0 and b'Selected paths found.' in proc.stdout
            and len(paths)==len(GOALS) and {x.rsplit(' -> ',1)[1] for x in paths}==GOALS)
        stats['replayed_modules']=checked
        okay=okay and stats['dependency_trace_passed']
        stats['additional_checks']='PASS' if okay else 'FAIL'
        if not okay:
            stats.update(module_run_status='FAIL',final_theorem_proved=False,differential_statement_proved=False,
                         terminal_statement_proved=False,terminal_differential_proved=False,terminal_exclusions_checked=False,
                         flat_statement_proved=False,flat_differential_proved=False,flat_exclusions_checked=False,
                         flat_margin_checked=False,half_margin_checked=False,
                         aux_statement_proved=False,aux_differential_proved=False,
                         aux_exclusions_checked=False,aux_estimate_checked=False,
                         schanuel_formalization_complete=False)
            log('Additional checks failed. See the replay and trace logs.')
        data['summary.json']=asjson(stats)
    if opts.target=='full':
        stats.update(mathdb_local_check=False, mathdb_official_check='NOT_RUN')
        if stats['final_theorem_proved']:
            log('Checking Submission.lean locally against the frozen MathDB statement body')
            try:
                stats['mathdb_local_axioms']=mathdb_check.local_check(e,data,parse)
                stats['mathdb_local_check']=True
                log('LOCAL MATHDB TARGET: PASS. Official MathDB verification is separate.')
            except (OSError, ValueError, subprocess.SubprocessError) as exc:
                data['mathdb/error.txt']=(str(exc)+'\n').encode()
                stats.update(module_run_status='FAIL', additional_checks='FAIL')
                log('Local MathDB target check failed. '+str(exc))
        data['summary.json']=asjson(stats)
    if opts.target=='full' and opts.keep_going:
        compare_statements(selected,rows,e,data)
    log(json.dumps(stats,sort_keys=True))
    log('INTEGRATED THEOREM: '+('PROVED' if stats['final_theorem_proved'] else 'NOT ESTABLISHED BY THIS RUN'))
    log('Scope limited to the integrated Lean statements with OpenAI inputs.')
    out=opts.output if opts.output else sys.stdout.buffer
    write_zip(out,data)
    return 0 if stats['module_run_status']=='PASS' else 1

if __name__=='__main__':
    sys.exit(main())

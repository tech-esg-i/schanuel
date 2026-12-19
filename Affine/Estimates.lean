module

public import Affine.Logarithms
public import OAI.NumberTheory.Transcendence.Schanuel.Approximation.Construction
public import OAI.NumberTheory.Transcendence.Schanuel.Places.Mass
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Index
public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Comparison
public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Kummer
public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Lehmer

@[expose] public section

/-! Arithmetic exclusion using the orbit, gap and mass results. -/
namespace Schanuel.Estimates
open OAI.NumberTheory.Transcendence.Schanuel

theorem sheet_orbits : Orbit.SheetOrbits :=
  @Orbit.SheetOrbits.of_estimates
    (@Orbit.Estimates.of_estimates (@Orbit.Separation.of_estimates))

theorem arithmetic (h : ArithmeticPlane.NoApproxData) : NoCounterexample :=
  @NoCounterexample.of_estimates (@PolynomialGap.Sheets.of_estimates)
    (@sheet_orbits) (@Places.PacketBound.of_estimates) h

theorem both (h : ArithmeticPlane.NoApproxData) :
    SchanuelStatement ∧ DifferentialStatement :=
  Logarithms.reduce (arithmetic h)

end Schanuel.Estimates
#print axioms Schanuel.Estimates.sheet_orbits
#print axioms Schanuel.Estimates.arithmetic
#print axioms Schanuel.Estimates.both

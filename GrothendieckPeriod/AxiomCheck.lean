/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod

/-!
# Axiom Verification Target

Run lake env lean GrothendieckPeriod/AxiomCheck.lean in CI to verify that all
core theorems in GrothendieckPeriod rely strictly on standard Lean axioms
propext, Classical.choice, Quot.sound) without sorryAx.
-/

#print axioms GrothendieckPeriod.cycle_iff_rational_periods
#print axioms GrothendieckPeriod.GPC_P1_H2
#print axioms GrothendieckPeriod.HasRationalPeriods.pullback
#print axioms GrothendieckPeriod.GPC_SpecQBar_H0
#print axioms GrothendieckPeriod.GPC.directSum
#print axioms GrothendieckPeriod.grothendieck_period_projective_line
#print axioms GrothendieckPeriod.chudnovsky_elliptic_periods
#print axioms GrothendieckPeriod.GPC_CM_elliptic_curve
#print axioms GrothendieckPeriod.PiTranscendence.transcendental_pi
#print axioms GrothendieckPeriod.lindemannPiTranscendental
#print axioms GrothendieckPeriod.tatePeriod_eq
#print axioms GrothendieckPeriod.transcendental_tatePeriod
#print axioms GrothendieckPeriod.P1_H2_algebraicCycleSubspace_ne_top
#print axioms GrothendieckPeriod.SpecQBar_H0_algebraicCycleSubspace_ne_top
#print axioms GrothendieckPeriod.CMEllipticMotiveData.trdeg_eq_galoisDim
#print axioms GrothendieckPeriod.periodTuple_legendre

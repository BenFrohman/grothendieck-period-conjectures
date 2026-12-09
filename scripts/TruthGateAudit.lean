/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod.Semantics

/-!
# Truth Gate axiom audit

Run by `scripts/verify-lock.sh` with `lake env lean scripts/TruthGateAudit.lean`. Every locked
public theorem and every intended correspondence must depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms GrothendieckPeriod.Semantics.transcendental_pi_locked
#print axioms GrothendieckPeriod.Semantics.grothendieck_period_projective_line_locked
#print axioms GrothendieckPeriod.Semantics.GPC_P1_H2_locked
#print axioms GrothendieckPeriod.Semantics.GPC_SpecQBar_H0_locked
#print axioms GrothendieckPeriod.Semantics.directSum_locked
#print axioms GrothendieckPeriod.Semantics.GPC_CM_elliptic_curve_locked
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_lindemann
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_p1
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_gpcp1
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_gpcpt
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_dsum
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_cm
#print axioms GrothendieckPeriod.Semantics.tatePeriod_eq_locked
#print axioms GrothendieckPeriod.Semantics.periodTuple_legendre_locked
#print axioms GrothendieckPeriod.Semantics.trdeg_eq_galoisDim_locked
#print axioms GrothendieckPeriod.Semantics.P1_H2_algebraicCycleSubspace_ne_top_locked
#print axioms GrothendieckPeriod.Semantics.SpecQBar_H0_algebraicCycleSubspace_ne_top_locked
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_tateperiod
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_legendre
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_natstep
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_p1top
#print axioms GrothendieckPeriod.Semantics.intended_correspondence_pttop

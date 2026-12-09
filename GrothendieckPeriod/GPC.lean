/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Algebraic.Defs
import GrothendieckPeriod.PiTranscendental

/-!
# GrothendieckPeriod.GPC

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace GrothendieckPeriod

universe u

/-- Abstract cohomological setup for a smooth projective variety X over \overline{Q}. -/
structure VarietyCohomology (k : ℕ) where
  /-- Algebraic de Rham cohomology H^{2k}_{dR}(X / \overline{Q}) -/
  H_dR : Type u
  [addCommGroup_dR : AddCommGroup H_dR]
  [module_dR : Module ℚ H_dR]
  /-- Rational Betti homology H_{2k}(X^{an}_ℂ, ℚ) -/
  H_Betti : Type u
  [addCommGroup_Betti : AddCommGroup H_Betti]
  [module_Betti : Module ℚ H_Betti]
  /-- The period pairing ∫_γ α ∈ ℂ -/
  periodPairing : H_Betti →ₗ[ℚ] H_dR →ₗ[ℚ] ℂ
  /-- Rational algebraic cycle classes CH^k(X)_ℚ → H^{2k}_{dR}(X / \overline{Q}) -/
  algebraicCycleSubspace : Submodule ℚ H_dR
  /-- Every algebraic cycle has rational periods after dividing by (2πi)^k -/
  cycle_periods_rational :
    ∀ α ∈ algebraicCycleSubspace, ∀ γ : H_Betti,
      ∃ q : ℚ, periodPairing γ α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ k

attribute [instance] VarietyCohomology.addCommGroup_dR VarietyCohomology.module_dR
attribute [instance] VarietyCohomology.addCommGroup_Betti VarietyCohomology.module_Betti

/-- The condition that α ∈ H^{2k}_{dR}(X) has rational periods after Tate twist. -/
def HasRationalPeriods {k : ℕ} (X : VarietyCohomology k) (α : X.H_dR) : Prop :=
  ∀ γ : X.H_Betti, ∃ q : ℚ, X.periodPairing γ α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ k

/-- Bost–Charles cohomological formulation GPC^k(X):
Any de Rham class with rational normalized periods comes from an algebraic cycle. -/
def GPC {k : ℕ} (X : VarietyCohomology k) : Prop :=
  ∀ α : X.H_dR, HasRationalPeriods X α → α ∈ X.algebraicCycleSubspace

/-- Theorem: Under GPC^k(X), a de Rham class comes from an algebraic cycle
if and only if its normalized periods are rational. -/
theorem cycle_iff_rational_periods {k : ℕ} (X : VarietyCohomology k) (hGPC : GPC X)
    (α : X.H_dR) :
    α ∈ X.algebraicCycleSubspace ↔ HasRationalPeriods X α := by
  constructor
  · intro hα
    exact X.cycle_periods_rational α hα
  · intro hper
    exact hGPC α hper

/-- Lindemann's theorem (1882): π is transcendental over ℚ. -/
def LindemannPiTranscendental : Prop := Transcendental ℚ Real.pi

/-- **Lindemann's theorem, proved** (no hypothesis): the full proof is
`GrothendieckPeriod.PiTranscendence.transcendental_pi` in `GrothendieckPeriod/PiTranscendental.lean`,
built on Mathlib's analytic part of Lindemann–Weierstrass plus the Galois-theoretic algebraic part. -/
theorem lindemannPiTranscendental : LindemannPiTranscendental :=
  PiTranscendence.transcendental_pi

/-- The Grothendieck period conjecture for the Tate motive Q(-1) (or H^2(P^1))
reduces to the transcendence of π over ℚ. **Unconditional**: Lindemann's theorem is proved in
`GrothendieckPeriod/PiTranscendental.lean`. -/
theorem grothendieck_period_projective_line : Transcendental ℚ Real.pi :=
  lindemannPiTranscendental

end GrothendieckPeriod

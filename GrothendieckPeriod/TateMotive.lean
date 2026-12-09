/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod.GPC
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearMap

/-!
# GPC¹(ℙ¹) in a non-degenerate model, and functoriality

This module provides:
1. An explicit instantiation `P1_H2` of `VarietyCohomology 1` modelling `H²(ℙ¹)` (the Tate motive
   `ℚ(-1)`): the de Rham space is `ℂ` (complex coefficients; the generator `1` is the class
   `c₁(𝒪(1))`, normalized so that its period is `2πi`), the Betti space is `ℚ`, the period pairing is
   `(γ, α) ↦ γ · α · 2πi`, and the algebraic subspace is the `ℚ`-span of the hyperplane class `1`.
   It is a proper subspace (`P1_H2_algebraicCycleSubspace_ne_top`: `i` is not in it).
2. `GPC_P1_H2 : GPC P1_H2`: a class `α ∈ ℂ` whose periods are rational multiples of `2πi` is a
   rational multiple of the hyperplane class. The proof cancels `2πi ≠ 0`; it does not use the
   transcendence of `π` (the Bost–Charles conjecture GPC¹(ℙ¹) is elementary).
3. A morphism structure `CohomologyHom` and a proof that `HasRationalPeriods` is preserved under
   pullbacks.

Before the review fix the de Rham space was `ℚ` and the algebraic subspace was `⊤`, so `GPC_P1_H2`
held for the trivial reason that every class was declared algebraic.
-/

namespace GrothendieckPeriod

/-- The period pairing `(γ, α) ↦ γ · α · (2πi)` on `ℚ × ℂ → ℂ`, bilinear over `ℚ`. -/
noncomputable def tatePeriodPairing : ℚ →ₗ[ℚ] ℂ →ₗ[ℚ] ℂ :=
  LinearMap.mk₂ ℚ (fun (γ : ℚ) (α : ℂ) => (γ : ℂ) * α * (2 * Real.pi * Complex.I))
    (fun _ _ _ => by push_cast; ring)
    (fun _ _ _ => by
      simp only [smul_eq_mul, Rat.smul_def, Algebra.smul_def, eq_ratCast]
      push_cast
      ring)
    (fun _ _ _ => by push_cast; ring)
    (fun _ _ _ => by
      simp only [smul_eq_mul, Rat.smul_def, Algebra.smul_def, eq_ratCast]
      push_cast
      ring)

theorem tatePeriodPairing_apply (γ : ℚ) (α : ℂ) :
    tatePeriodPairing γ α = (γ : ℂ) * α * (2 * Real.pi * Complex.I) := by
  simp only [tatePeriodPairing, LinearMap.mk₂_apply]

/-- Explicit cohomological realization of `H²(ℙ¹)` (the Tate motive `ℚ(-1)`), non-degenerate:
de Rham space `ℂ`, Betti space `ℚ`, and algebraic subspace the `ℚ`-span of the hyperplane class
`1` (not `⊤`). -/
noncomputable def P1_H2 : VarietyCohomology 1 where
  H_dR := ℂ
  H_Betti := ℚ
  periodPairing := tatePeriodPairing
  algebraicCycleSubspace := Submodule.span ℚ {(1 : ℂ)}
  cycle_periods_rational := by
    intro α hα γ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hα
    refine ⟨γ * a, ?_⟩
    rw [tatePeriodPairing_apply, rat_smul_one_complex, pow_one]
    rw [Rat.cast_mul]

/-- A class `α` whose period against the Betti generator is a rational multiple `q · 2πi` equals
`q`. -/
theorem tate_eq_of_rational_period (α : ℂ) (q : ℚ)
    (hq : tatePeriodPairing 1 α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ 1) : α = q := by
  rw [tatePeriodPairing_apply, Rat.cast_one, one_mul, pow_one] at hq
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact mul_right_cancel₀ h2pi hq

/-- The model is non-degenerate: its algebraic subspace is not the whole de Rham space. -/
theorem P1_H2_algebraicCycleSubspace_ne_top : P1_H2.algebraicCycleSubspace ≠ ⊤ := by
  intro h
  have h' : Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) = ⊤ := h
  exact complex_I_notMem_rat_span_one (by rw [h']; exact Submodule.mem_top)

/-- **GPC¹(ℙ¹) in the non-degenerate model**, no hypothesis: every class of `H²_dR(ℙ¹) ⊗ ℂ` whose
periods are rational multiples of `2πi` is a rational multiple of the hyperplane class. -/
theorem GPC_P1_H2 : GPC P1_H2 := by
  intro α hα
  obtain ⟨q, hq⟩ := hα (1 : ℚ)
  have e : α = (q : ℂ) := tate_eq_of_rational_period α q hq
  exact Submodule.mem_span_singleton.mpr ⟨q, by rw [rat_smul_one_complex, e]⟩

/-- Consequently, a class in H²_{dR}(ℙ¹) is algebraic if and only if
its normalized periods are rational (no hypothesis). -/
theorem P1_H2_cycle_iff_rational_periods (α : P1_H2.H_dR) :
    α ∈ P1_H2.algebraicCycleSubspace ↔ HasRationalPeriods P1_H2 α :=
  cycle_iff_rational_periods P1_H2 GPC_P1_H2 α

/-- A morphism of cohomological realizations compatible with the period pairing
(for instance, induced by a morphism of smooth projective varieties f : X → Y). -/
structure CohomologyHom {k : ℕ} (X Y : VarietyCohomology k) where
  pullback_dR : Y.H_dR →ₗ[ℚ] X.H_dR
  pushforward_Betti : X.H_Betti →ₗ[ℚ] Y.H_Betti
  /-- Adjunction / projection formula: ∫_γ f*α = ∫_{f_* γ} α -/
  pairing_compat :
    ∀ (γ : X.H_Betti) (α : Y.H_dR),
      X.periodPairing γ (pullback_dR α) = Y.periodPairing (pushforward_Betti γ) α

/-- **Theorem** (no hypothesis): having rational normalized periods is preserved
under pullback along any compatible morphism of cohomological realizations. -/
theorem HasRationalPeriods.pullback {k : ℕ} {X Y : VarietyCohomology k}
    (f : CohomologyHom X Y) {α : Y.H_dR} (hα : HasRationalPeriods Y α) :
    HasRationalPeriods X (f.pullback_dR α) := by
  intro γ
  rcases hα (f.pushforward_Betti γ) with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [f.pairing_compat, hq]

end GrothendieckPeriod

/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod.GPC
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Point Cohomology GPC⁰(Spec Q̄) and Direct Sums

This module provides:
1. SpecQBar_H0: an explicit instantiation of VarietyCohomology 0 modelling H⁰(Spec Q̄), with
   de Rham space ℂ (complex coefficients; `1` is the fundamental class of the point), Betti space ℚ,
   pairing (γ, α) ↦ γ · α, and algebraic subspace the ℚ-span of `1` (a proper subspace,
   `SpecQBar_H0_algebraicCycleSubspace_ne_top`), with a sorry-free proof
   GPC_SpecQBar_H0 : GPC SpecQBar_H0 (a class with rational periods is a rational multiple of the
   fundamental class). Before the review fix the de Rham space was ℚ and the algebraic subspace
   was ⊤, which made the theorem trivially true.
2. VarietyCohomology.directSum: The direct sum X ⊕ Y of two cohomological
   realizations in degree 2k (modeling disjoint unions of varieties X ⊔ Y
   or Künneth summands).
3. GPC.directSum: a sorry-free proof (no hypothesis beyond GPC X and GPC Y) that if GPC X
   and GPC Y hold, then GPC (X.directSum Y) holds.
-/

namespace GrothendieckPeriod

/-- The period pairing `(γ, α) ↦ γ · α` on `ℚ × ℂ → ℂ` for H⁰(Spec Q̄). -/
noncomputable def pointPeriodPairing : ℚ →ₗ[ℚ] ℂ →ₗ[ℚ] ℂ :=
  LinearMap.mk₂ ℚ (fun (γ : ℚ) (α : ℂ) => (γ : ℂ) * α)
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

theorem pointPeriodPairing_apply (γ : ℚ) (α : ℂ) : pointPeriodPairing γ α = (γ : ℂ) * α := by
  simp only [pointPeriodPairing, LinearMap.mk₂_apply]

/-- Explicit cohomological realization of H⁰(Spec Q̄) (the unit motive ℚ(0)), non-degenerate:
de Rham space `ℂ`, Betti space `ℚ`, algebraic subspace the `ℚ`-span of the fundamental class `1`. -/
noncomputable def SpecQBar_H0 : VarietyCohomology 0 where
  H_dR := ℂ
  H_Betti := ℚ
  periodPairing := pointPeriodPairing
  algebraicCycleSubspace := Submodule.span ℚ {(1 : ℂ)}
  cycle_periods_rational := by
    intro α hα γ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hα
    refine ⟨γ * a, ?_⟩
    rw [pointPeriodPairing_apply, rat_smul_one_complex, pow_zero, mul_one]
    rw [Rat.cast_mul]

/-- A class `α` whose period against the Betti generator is a rational number `q` equals `q`. -/
theorem point_eq_of_rational_period (α : ℂ) (q : ℚ)
    (hq : pointPeriodPairing 1 α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ 0) : α = q := by
  rwa [pointPeriodPairing_apply, Rat.cast_one, one_mul, pow_zero, mul_one] at hq

/-- The model is non-degenerate: its algebraic subspace is not the whole de Rham space. -/
theorem SpecQBar_H0_algebraicCycleSubspace_ne_top : SpecQBar_H0.algebraicCycleSubspace ≠ ⊤ := by
  intro h
  have h' : Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) = ⊤ := h
  exact complex_I_notMem_rat_span_one (by rw [h']; exact Submodule.mem_top)

/-- **GPC⁰(Spec Q̄) in the non-degenerate model**, no hypothesis: every class whose periods are
rational is a rational multiple of the fundamental class. -/
theorem GPC_SpecQBar_H0 : GPC SpecQBar_H0 := by
  intro α hα
  obtain ⟨q, hq⟩ := hα (1 : ℚ)
  have e : α = (q : ℂ) := point_eq_of_rational_period α q hq
  exact Submodule.mem_span_singleton.mpr ⟨q, by rw [rat_smul_one_complex, e]⟩

/-- The period pairing of a direct sum: (γ, α) ↦ ∫_{γ₁} α₁ + ∫_{γ₂} α₂. -/
noncomputable def directSumPairing {k : ℕ} (X Y : VarietyCohomology k) :
    (X.H_Betti × Y.H_Betti) →ₗ[ℚ] (X.H_dR × Y.H_dR) →ₗ[ℚ] ℂ :=
  LinearMap.mk₂ ℚ (fun γ α => X.periodPairing γ.1 α.1 + Y.periodPairing γ.2 α.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add])

theorem directSumPairing_apply {k : ℕ} (X Y : VarietyCohomology k)
    (γ : X.H_Betti × Y.H_Betti) (α : X.H_dR × Y.H_dR) :
    directSumPairing X Y γ α = X.periodPairing γ.1 α.1 + Y.periodPairing γ.2 α.2 :=
  rfl

/-- Direct sum of two VarietyCohomology k structures (modeling disjoint unions X ⊔ Y). -/
noncomputable def VarietyCohomology.directSum {k : ℕ} (X Y : VarietyCohomology k) :
    VarietyCohomology k where
  H_dR := X.H_dR × Y.H_dR
  H_Betti := X.H_Betti × Y.H_Betti
  periodPairing := directSumPairing X Y
  algebraicCycleSubspace := X.algebraicCycleSubspace.prod Y.algebraicCycleSubspace
  cycle_periods_rational := by
    intro α hα γ
    obtain ⟨hα₁, hα₂⟩ := Submodule.mem_prod.mp hα
    obtain ⟨q₁, hq₁⟩ := X.cycle_periods_rational α.1 hα₁ γ.1
    obtain ⟨q₂, hq₂⟩ := Y.cycle_periods_rational α.2 hα₂ γ.2
    refine ⟨q₁ + q₂, ?_⟩
    rw [directSumPairing_apply, hq₁, hq₂]
    push_cast
    ring

/-- Left injection of H_Betti into the direct sum. -/
def VarietyCohomology.inlBetti {k : ℕ} (X Y : VarietyCohomology k) (γ : X.H_Betti) :
    (X.directSum Y).H_Betti :=
  (γ, 0)

/-- Right injection of H_Betti into the direct sum. -/
def VarietyCohomology.inrBetti {k : ℕ} (X Y : VarietyCohomology k) (γ : Y.H_Betti) :
    (X.directSum Y).H_Betti :=
  (0, γ)

/-- **Theorem**: if GPC^k(X) and GPC^k(Y) hold, then GPC^k(X ⊕ Y) holds. -/
theorem GPC.directSum {k : ℕ} {X Y : VarietyCohomology k}
    (hX : GPC X) (hY : GPC Y) : GPC (X.directSum Y) := by
  intro α hα
  apply Submodule.mem_prod.mpr
  constructor
  · apply hX
    intro γ₁
    rcases hα (X.inlBetti Y γ₁) with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [← hq]
    change X.periodPairing γ₁ α.1 = X.periodPairing γ₁ α.1 + Y.periodPairing 0 α.2
    rw [map_zero, LinearMap.zero_apply, add_zero]
  · apply hY
    intro γ₂
    rcases hα (X.inrBetti Y γ₂) with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [← hq]
    change Y.periodPairing γ₂ α.2 = X.periodPairing 0 α.1 + Y.periodPairing γ₂ α.2
    rw [map_zero, LinearMap.zero_apply, zero_add]

end GrothendieckPeriod

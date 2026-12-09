/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# The Weierstrass ζ-function of a lattice

Stage 1 of the formalization path toward Chudnovsky's theorem. Mathlib provides the Weierstrass
`℘`-function of a `PeriodPair` with its locally uniform convergence. This file builds the
Weierstrass `ζ`-function

`ζ(z) = 1/z + ∑'_{l ∈ Λ, l ≠ 0} (1/(z - l) + 1/l + z/l²)`,

proves that the defining series converges locally uniformly on `ℂ`, that `ζ` is holomorphic off
the lattice, and that `ζ` is odd. The summand is written in the closed form
`z² / ((z - l) l²)`, which equals `1/(z - l) + 1/l + z/l²` for `z ≠ l`, `l ≠ 0`.
-/

noncomputable section

open Filter Topology

set_option maxHeartbeats 1000000

namespace PeriodPair

variable (L : PeriodPair)

/-- The summand of the Weierstrass ζ-series at a lattice point `l`, in closed form
`z² / ((z - l) l²)`; the `l = 0` term is omitted (it is the separate `1/z`). -/
def zetaTerm (l : L.lattice) (z : ℂ) : ℂ :=
  if (l : ℂ) = 0 then 0 else z ^ 2 / ((z - l) * (l : ℂ) ^ 2)

/-- The Weierstrass ζ-function `ζ(z) = 1/z + ∑'_{l ≠ 0} z² / ((z - l) l²)`. -/
def zeta (z : ℂ) : ℂ := 1 / z + ∑' l : L.lattice, L.zetaTerm l z

/-- The closed form agrees with the classical three-term summand. -/
lemma zetaTerm_eq (l : L.lattice) (z : ℂ) (hl : (l : ℂ) ≠ 0) (hz : z ≠ l) :
    L.zetaTerm l z = 1 / (z - l) + 1 / l + z / (l : ℂ) ^ 2 := by
  have hzl : z - l ≠ 0 := sub_ne_zero.mpr hz
  simp only [zetaTerm, hl, ↓reduceIte]
  field_simp
  ring

/-- The basic estimate: for `‖s‖ < r` and `2r ≤ ‖l‖`, the summand is at most `2 r² ‖l‖⁻³`. -/
lemma zeta_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖s ^ 2 / ((s - l) * l ^ 2)‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith
  have hsl : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l s
    linarith
  have hsl0 : 0 < ‖s - l‖ := by linarith
  have hs0 : 0 ≤ ‖s‖ := norm_nonneg s
  calc ‖s ^ 2 / ((s - l) * l ^ 2)‖
      = ‖s‖ ^ 2 / (‖s - l‖ * ‖l‖ ^ 2) := by simp [norm_div]
    _ ≤ r ^ 2 / ((‖l‖ / 2) * ‖l‖ ^ 2) := by
        gcongr
        all_goals first | exact hs.le | exact hsl | positivity
    _ = 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hl.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : ‖l‖ ≠ 0 := ne_of_gt hl
        field_simp

/-- **Locally uniform convergence** of the ζ-series (without the `1/z` term). -/
lemma hasSumLocallyUniformly_zetaTerm :
    HasSumLocallyUniformly L.zetaTerm (fun z => ∑' l : L.lattice, L.zetaTerm l z) := by
  refine L.hasSumLocallyUniformly_aux (u := (2 * · ^ 2 * ‖·‖ ^ (-3 : ℝ))) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro R hR s hs l hlR
  have hl0 : (l : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlR
    linarith
  simp only [zetaTerm, hl0, ↓reduceIte]
  exact zeta_bound r hr s hs (l : ℂ) (by rw [hlR]; exact hR)

lemma hasSum_zetaTerm (z : ℂ) :
    HasSum (fun l : L.lattice ↦ L.zetaTerm l z) (∑' l : L.lattice, L.zetaTerm l z) :=
  L.hasSumLocallyUniformly_zetaTerm.hasSum

/-- Each summand is holomorphic off the lattice. -/
lemma differentiableOn_zetaTerm (l : L.lattice) :
    DifferentiableOn ℂ (L.zetaTerm l) L.latticeᶜ := by
  by_cases hl : (l : ℂ) = 0
  · have h : L.zetaTerm l = fun _ => 0 := by
      funext z
      simp only [zetaTerm, hl, ↓reduceIte]
    rw [h]
    exact differentiableOn_const 0
  · have h : L.zetaTerm l = fun z => z ^ 2 / ((z - l) * (l : ℂ) ^ 2) := by
      funext z
      simp only [zetaTerm, hl, ↓reduceIte]
    rw [h]
    refine DifferentiableOn.fun_div (by fun_prop) (by fun_prop) fun x hx => ?_
    refine mul_ne_zero (sub_ne_zero.mpr fun hxl => hx ?_) (pow_ne_zero _ hl)
    rw [hxl]
    exact l.2

/-- The ζ-series (without `1/z`) is holomorphic off the lattice. -/
lemma differentiableOn_tsum_zetaTerm :
    DifferentiableOn ℂ (fun z => ∑' l : L.lattice, L.zetaTerm l z) L.latticeᶜ :=
  L.hasSumLocallyUniformly_zetaTerm.hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ ↦ .fun_sum fun i _ ↦ L.differentiableOn_zetaTerm i)
    L.isClosed_lattice.isOpen_compl

/-- `ζ` is holomorphic off the lattice. -/
lemma differentiableOn_zeta : DifferentiableOn ℂ L.zeta L.latticeᶜ := by
  show DifferentiableOn ℂ (fun z => 1 / z + ∑' l : L.lattice, L.zetaTerm l z) L.latticeᶜ
  refine DifferentiableOn.fun_add ?_ L.differentiableOn_tsum_zetaTerm
  refine DifferentiableOn.fun_div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rintro rfl
  exact hx (zero_mem _)

/-- `ζ` is odd. -/
lemma zeta_neg (z : ℂ) : L.zeta (-z) = -L.zeta z := by
  simp only [zeta]
  rw [← (Equiv.neg L.lattice).tsum_eq]
  have h : ∀ l : L.lattice, L.zetaTerm (Equiv.neg L.lattice l) (-z) = -L.zetaTerm l z := by
    intro l
    simp only [zetaTerm, Equiv.neg_apply, NegMemClass.coe_neg, neg_eq_zero]
    split_ifs
    · simp
    · simp only [neg_sq]
      rw [show (-z - -(l : ℂ)) = -(z - (l : ℂ)) by ring, neg_mul, div_neg]
  simp_rw [h, tsum_neg]
  ring

end PeriodPair

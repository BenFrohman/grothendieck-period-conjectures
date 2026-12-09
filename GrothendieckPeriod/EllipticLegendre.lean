/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod.EllipticQuasiPeriod

/-!
# Legendre's relation

For a `PeriodPair` with `Im(ω₂/ω₁) > 0` and the quasi-periods `ηᵢ = 2 ζ(ωᵢ/2)`
(`PeriodPair.eta₁`, `PeriodPair.eta₂`, so that `ζ(z + ωᵢ) = ζ(z) + ηᵢ`):

`η₁ ω₂ − η₂ ω₁ = 2πi`   (`PeriodPair.legendre`).

**Sign convention.** This is the classical normalization (Whittaker–Watson, Waldschmidt), for the
orientation `Im(ω₂/ω₁) > 0`. The structure `GrothendieckPeriod.EllipticPeriodQuadruple` of this
repository records `ω₁η₂ − ω₂η₁ = 2πi`, which is the *opposite* sign; the two agree after exchanging
the indices `1 ↔ 2`.

**Proof (no parallelogram contour).** Put `τ = ω₂/ω₁` and `H(w) = ω₁ ζ(ω₁ w) − ω₁η₁ w`. Then
`H(w + 1) = H(w)` and `H(w + τ) = H(w) − c` with `c = η₁ω₂ − η₂ω₁`, off the scaled lattice.
Write `π cot(πw) = 1/w + S(w)` with the Mittag-Leffler tail `S` (`cotTail`), which is holomorphic on
`|Re w| < 3/4`. The function `G(w) = ω₁ T(ω₁ w) − ω₁η₁ w − S(w)` (`T` the ζ-series without `1/z`)
is holomorphic on the rectangle `[−1/2, 1/2] × [−Im τ/2, Im τ/2]`, and `H = G + π cot(π ·)` off `ℤ`.
Cauchy's theorem for that axis-parallel rectangle, with the vertical sides cancelling by
`1`-periodicity, gives `∫ G` equal on the two horizontal sides. The horizontal integrals of
`π cot(π ·)` over a period are `−πi` above the real axis and `+πi` below it (fundamental theorem of
calculus with the primitive `log(1 − e^{2πiw})`). Finally `∫ H` at height `Im τ/2` equals `∫ H` at
height `−Im τ/2` minus `c` (shift by `τ`, then `1`-periodicity). Hence `c = 2πi`.
-/

noncomputable section

open Filter Topology Set intervalIntegral

set_option maxHeartbeats 1000000

namespace PeriodPair

variable (L : PeriodPair)

lemma ω₁_ne_zero' : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

/-- `τ = ω₂ / ω₁`. -/
def tau : ℂ := L.ω₂ / L.ω₁

/-- The ζ-series without the `1/z` term. -/
def zetaTail (z : ℂ) : ℂ := ∑' l : L.lattice, L.zetaTerm l z

lemma zeta_eq_add_zetaTail (z : ℂ) : L.zeta z = 1 / z + L.zetaTail z := rfl

/-- The ζ-series without `1/z` is holomorphic off `Λ ∖ {0}` (in particular at `0`). -/
lemma differentiableOn_zetaTail :
    DifferentiableOn ℂ L.zetaTail (L.lattice \ {0})ᶜ := by
  refine L.hasSumLocallyUniformly_zetaTerm.hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ ↦ .fun_sum fun i _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  by_cases hl : (i : ℂ) = 0
  · have h : L.zetaTerm i = fun _ => 0 := by
      funext z
      simp only [zetaTerm, hl, ↓reduceIte]
    rw [h]
    exact differentiableOn_const 0
  · have h : L.zetaTerm i = fun z => z ^ 2 / ((z - i) * (i : ℂ) ^ 2) := by
      funext z
      simp only [zetaTerm, hl, ↓reduceIte]
    rw [h]
    refine DifferentiableOn.fun_div (by fun_prop) (by fun_prop) fun x hx => ?_
    refine mul_ne_zero (sub_ne_zero.mpr fun hxi => hx ?_) (pow_ne_zero _ hl)
    rw [hxi]
    exact ⟨i.2, hl⟩

/-! ### Where the scaled lattice meets a horizontal strip -/

/-- If `ω₁ w ∈ Λ` and `|Im w| < Im τ`, then `w` is an integer. -/
lemma exists_int_of_mul_mem (hτ : 0 < L.tau.im) (w : ℂ) (hw : L.ω₁ * w ∈ L.lattice)
    (him : |w.im| < L.tau.im) : ∃ m : ℤ, w = m := by
  have hω := L.ω₁_ne_zero'
  obtain ⟨m, n, e⟩ := mem_lattice.mp hw
  have hwmn : w = m + n * L.tau := by
    apply mul_left_cancel₀ hω
    rw [← e, tau]
    first | (field_simp; ring) | field_simp | ring
  have himn : w.im = n * L.tau.im := by
    rw [hwmn]
    simp
  have hn : n = 0 := by
    rw [himn, abs_mul, abs_of_pos hτ] at him
    have h1 : |(n : ℝ)| < 1 := by
      by_contra hcon
      push_neg at hcon
      nlinarith
    have h2 : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp h2
  exact ⟨m, by rw [hwmn, hn]; simp⟩

lemma int_eq_zero_of_abs_le_half (m : ℤ) (h : |(m : ℝ)| ≤ 1 / 2) : m = 0 := by
  rw [abs_le] at h
  have h1 : (m : ℝ) < 1 := by linarith [h.2]
  have h2 : (-1 : ℝ) < m := by linarith [h.1]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  omega

lemma int_ne_half (m : ℤ) : (m : ℝ) ≠ 1 / 2 := by
  intro h
  have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * m = 1 := by exact_mod_cast h2
  omega

lemma int_ne_neg_half (m : ℤ) : (m : ℝ) ≠ -(1 / 2) := by
  intro h
  have h2 : ((2 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : 2 * m = -1 := by exact_mod_cast h2
  omega

/-- A point with `|Im w| < Im τ` and `Im w ≠ 0` is not on the scaled lattice. -/
lemma mul_notMem_of_im_ne_zero (hτ : 0 < L.tau.im) (w : ℂ) (him : |w.im| < L.tau.im)
    (h0 : w.im ≠ 0) : L.ω₁ * w ∉ L.lattice := by
  intro hw
  obtain ⟨m, rfl⟩ := L.exists_int_of_mul_mem hτ w hw him
  simp at h0

/-- A point with `|Im w| < Im τ` and `Re w = ±1/2` is not on the scaled lattice. -/
lemma mul_notMem_of_re_eq_half (hτ : 0 < L.tau.im) (w : ℂ) (him : |w.im| < L.tau.im)
    (hre : w.re = 1 / 2 ∨ w.re = -(1 / 2)) : L.ω₁ * w ∉ L.lattice := by
  intro hw
  obtain ⟨m, rfl⟩ := L.exists_int_of_mul_mem hτ w hw him
  simp only [Complex.intCast_re] at hre
  rcases hre with h | h
  · exact int_ne_half m h
  · exact int_ne_neg_half m h

/-- A point of the closed rectangle `|Re w| ≤ 1/2`, `|Im w| < Im τ` is not in `Λ ∖ {0}` after
scaling. -/
lemma mul_notMem_sdiff (hτ : 0 < L.tau.im) (w : ℂ) (hre : |w.re| ≤ 1 / 2)
    (him : |w.im| < L.tau.im) : L.ω₁ * w ∉ (L.lattice \ {0} : Set ℂ) := by
  rintro ⟨hw, hw0⟩
  obtain ⟨m, rfl⟩ := L.exists_int_of_mul_mem hτ w hw him
  simp only [Complex.intCast_re] at hre
  have := int_eq_zero_of_abs_le_half m hre
  subst this
  simp at hw0

/-! ### The functions `H`, `G` and the cotangent -/

/-- `H(w) = ω₁ ζ(ω₁ w) − ω₁ η₁ w`. -/
def legH (w : ℂ) : ℂ := L.ω₁ * L.zeta (L.ω₁ * w) - L.ω₁ * L.eta₁ * w

/-- `P(w) = π cot(π w)`. -/
def cotP (w : ℂ) : ℂ := (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)

/-- The Mittag-Leffler tail `S(w) = ∑_{n ≥ 1} (1/(w − n) + 1/(w + n))`. -/
def cotTail (w : ℂ) : ℂ := ∑' n : ℕ, (1 / (w - ((n : ℂ) + 1)) + 1 / (w + ((n : ℂ) + 1)))

/-- `G(w) = ω₁ T(ω₁ w) − ω₁ η₁ w − S(w)`. -/
def legG (w : ℂ) : ℂ := L.ω₁ * L.zetaTail (L.ω₁ * w) - L.ω₁ * L.eta₁ * w - cotTail w

lemma cotP_eq (w : ℂ) (hw : w ∈ Complex.integerComplement) : cotP w = 1 / w + cotTail w := by
  have h := cot_series_rep' hw
  rw [cotP, cotTail, ← h]
  ring

lemma legH_eq (w : ℂ) (hw : w ∈ Complex.integerComplement) : L.legH w = L.legG w + cotP w := by
  have hω := L.ω₁_ne_zero'
  have h1 : L.ω₁ * (1 / (L.ω₁ * w)) = 1 / w := by
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hω, one_mul]
  rw [legH, legG, cotP_eq w hw, zeta_eq_add_zetaTail, mul_add, h1]
  ring

lemma legH_add_one (w : ℂ) (hw : L.ω₁ * w ∉ L.lattice) : L.legH (w + 1) = L.legH w := by
  rw [legH, legH, show L.ω₁ * (w + 1) = L.ω₁ * w + L.ω₁ by ring, L.zeta_add_ω₁ _ hw]
  ring

lemma legH_add_tau (w : ℂ) (hw : L.ω₁ * w ∉ L.lattice) :
    L.legH (w + L.tau) = L.legH w - (L.eta₁ * L.ω₂ - L.eta₂ * L.ω₁) := by
  have hω := L.ω₁_ne_zero'
  have e : L.ω₁ * (w + L.tau) = L.ω₁ * w + L.ω₂ := by
    rw [tau, mul_add, mul_div_cancel₀ _ hω]
  rw [legH, legH, e, L.zeta_add_ω₂ _ hw, tau]
  first | (field_simp; ring) | field_simp | ring

lemma cotP_add_one (w : ℂ) : cotP (w + 1) = cotP w := by
  rw [cotP, cotP, Complex.cot_pi_eq_exp_ratio, Complex.cot_pi_eq_exp_ratio]
  have : Complex.exp (2 * Real.pi * Complex.I * (w + 1)) = Complex.exp (2 * Real.pi * Complex.I * w) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [this]

lemma cotP_neg (w : ℂ) : cotP (-w) = -cotP w := by
  rw [cotP, cotP, mul_neg, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_neg,
    Complex.sin_neg, div_neg, mul_neg]

/-! ### The horizontal integrals of `π cot(π w)` -/

lemma norm_exp_lt_one (w : ℂ) (hw : 0 < w.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have : (2 * (Real.pi : ℂ) * Complex.I * w).re = -(2 * Real.pi * w.im) := by
    first | (simp [Complex.mul_re, Complex.mul_im]; ring) | simp [Complex.mul_re, Complex.mul_im]
  rw [this]
  have := Real.pi_pos
  nlinarith

lemma one_sub_exp_ne_zero (w : ℂ) (hw : 0 < w.im) :
    1 - Complex.exp (2 * Real.pi * Complex.I * w) ≠ 0 := by
  intro h
  have h1 : Complex.exp (2 * Real.pi * Complex.I * w) = 1 := by linear_combination -h
  have := norm_exp_lt_one w hw
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

/-- The derivative of `log(1 − e^{2πiw})`. -/
def cotD (w : ℂ) : ℂ :=
  -(Complex.exp (2 * Real.pi * Complex.I * w) * (2 * Real.pi * Complex.I * 1)) /
    (1 - Complex.exp (2 * Real.pi * Complex.I * w))

lemma hasDerivAt_log_one_sub_exp (w : ℂ) (hw : 0 < w.im) :
    HasDerivAt (fun t => Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * t))) (cotD w) w := by
  have hq : HasDerivAt (fun t => Complex.exp (2 * Real.pi * Complex.I * t))
      (Complex.exp (2 * Real.pi * Complex.I * w) * (2 * Real.pi * Complex.I * 1)) w :=
    ((hasDerivAt_id' w).const_mul (2 * Real.pi * Complex.I)).cexp
  have hslit : 1 - Complex.exp (2 * Real.pi * Complex.I * w) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 := Complex.re_le_norm (Complex.exp (2 * Real.pi * Complex.I * w))
    have h2 := norm_exp_lt_one w hw
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact (hq.const_sub 1).clog hslit

lemma cotP_eq_upper (w : ℂ) (hw : 0 < w.im) : cotP w = -((Real.pi : ℂ) * Complex.I) + cotD w := by
  have hne := one_sub_exp_ne_zero w hw
  rw [cotP, Complex.cot_pi_eq_exp_ratio, cotD]
  set e := Complex.exp (2 * Real.pi * Complex.I * w)
  have h1 : (Real.pi : ℂ) * ((e + 1) / (Complex.I * (1 - e))) =
      -(Real.pi : ℂ) * Complex.I * ((e + 1) * (1 / (1 - e))) := by
    simp only [div_mul_eq_div_mul_one_div, Complex.div_I, one_div, neg_mul, mul_neg, neg_inj]
    ring
  rw [h1]
  first | (field_simp; ring) | field_simp | ring

lemma continuous_cotD_line (y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => cotD ((x : ℂ) + y * Complex.I)) := by
  have hq : Continuous (fun x : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))
  show Continuous (fun x : ℝ =>
    -(Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I)) *
      (2 * Real.pi * Complex.I * 1)) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I))))
  exact Continuous.div₀ (hq.mul continuous_const).neg (continuous_const.sub hq)
    fun x => one_sub_exp_ne_zero _ (by simpa using hy)

/-- Above the real axis, `∫_{−1/2}^{1/2} π cot(π(x + iy)) dx = −πi`. -/
lemma integral_cotP_upper (y : ℝ) (hy : 0 < y) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), cotP ((x : ℂ) + y * Complex.I) = -((Real.pi : ℂ) * Complex.I) := by
  have him : ∀ x : ℝ, 0 < ((x : ℂ) + y * Complex.I).im := fun x => by simpa using hy
  have hcongr : ∀ x ∈ uIcc (-(1 / 2) : ℝ) (1 / 2), cotP ((x : ℂ) + y * Complex.I) =
      -((Real.pi : ℂ) * Complex.I) + cotD ((x : ℂ) + y * Complex.I) :=
    fun x _ => cotP_eq_upper _ (him x)
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_cotD_line y hy).intervalIntegrable _ _)]
  have hftc : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), cotD ((x : ℂ) + y * Complex.I) =
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ) + y * Complex.I))) -
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (((-(1 / 2) : ℝ) : ℂ) + y * Complex.I))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + y * Complex.I))))
      (fun x _ => ?_)
      ((continuous_cotD_line y hy).intervalIntegrable _ _)
    have h := (hasDerivAt_log_one_sub_exp ((x : ℂ) + y * Complex.I) (him x)).comp_add_const
      (x : ℂ) (y * Complex.I)
    exact h.comp_ofReal
  have hper : Complex.exp (2 * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ) + y * Complex.I)) =
      Complex.exp (2 * Real.pi * Complex.I * (((-(1 / 2) : ℝ) : ℂ) + y * Complex.I)) := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ) + y * Complex.I) =
        2 * Real.pi * Complex.I * (((-(1 / 2) : ℝ) : ℂ) + y * Complex.I) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hftc, hper, sub_self, add_zero, intervalIntegral.integral_const]
  norm_num

/-- Below the real axis, `∫_{−1/2}^{1/2} π cot(π(x + iy)) dx = πi` (by oddness). -/
lemma integral_cotP_lower (y : ℝ) (hy : y < 0) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), cotP ((x : ℂ) + y * Complex.I) = (Real.pi : ℂ) * Complex.I := by
  have h1 : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), cotP ((x : ℂ) + y * Complex.I) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), cotP (((-x : ℝ) : ℂ) + y * Complex.I) := by
    rw [intervalIntegral.integral_comp_neg (f := fun x : ℝ => cotP ((x : ℂ) + y * Complex.I))]
    norm_num
  have h2 : ∀ x : ℝ, cotP (((-x : ℝ) : ℂ) + y * Complex.I) =
      -cotP ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← cotP_neg]
    congr 1
    push_cast
    ring
  rw [h1, funext h2, intervalIntegral.integral_neg, integral_cotP_upper (-y) (by linarith)]
  ring

/-! ### Holomorphy of `G` on the rectangle -/

/-- The bound for the Mittag-Leffler tail on `|Re w| < 3/4`, `‖w‖ < R`. -/
lemma norm_cotTail_term_le (R : ℝ) (w : ℂ) (hre : |w.re| < 3 / 4) (hR : ‖w‖ < R) (n : ℕ) :
    ‖1 / (w - ((n : ℂ) + 1)) + 1 / (w + ((n : ℂ) + 1))‖ ≤ 32 * R * (1 / ((n : ℝ) + 1) ^ 2) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨hre1, hre2⟩ := abs_lt.mp hre
  have hm : (n : ℝ) + 1 - 3 / 4 ≤ ‖w - ((n : ℂ) + 1)‖ := by
    have := Complex.abs_re_le_norm (w - ((n : ℂ) + 1))
    have h2 : (w - ((n : ℂ) + 1)).re = w.re - ((n : ℝ) + 1) := by simp
    rw [h2] at this
    have h3 : (n : ℝ) + 1 - 3 / 4 ≤ |w.re - ((n : ℝ) + 1)| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    linarith
  have hp : (n : ℝ) + 1 - 3 / 4 ≤ ‖w + ((n : ℂ) + 1)‖ := by
    have := Complex.abs_re_le_norm (w + ((n : ℂ) + 1))
    have h2 : (w + ((n : ℂ) + 1)).re = w.re + ((n : ℝ) + 1) := by simp
    rw [h2] at this
    have h3 : (n : ℝ) + 1 - 3 / 4 ≤ |w.re + ((n : ℝ) + 1)| :=
      le_trans (by linarith) (le_abs_self _)
    linarith
  have hq : ((n : ℝ) + 1) / 4 ≤ (n : ℝ) + 1 - 3 / 4 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hm0 : 0 < ‖w - ((n : ℂ) + 1)‖ := by linarith
  have hp0 : 0 < ‖w + ((n : ℂ) + 1)‖ := by linarith
  have hne1 : w - ((n : ℂ) + 1) ≠ 0 := norm_pos_iff.mp hm0
  have hne2 : w + ((n : ℂ) + 1) ≠ 0 := norm_pos_iff.mp hp0
  have hsum : 1 / (w - ((n : ℂ) + 1)) + 1 / (w + ((n : ℂ) + 1)) =
      2 * w / ((w - ((n : ℂ) + 1)) * (w + ((n : ℂ) + 1))) := by
    first | (field_simp; ring) | field_simp | ring
  rw [hsum, norm_div, norm_mul, norm_mul]
  have hw2 : ‖(2 : ℂ)‖ * ‖w‖ ≤ 2 * R := by
    rw [Complex.norm_two]
    linarith [norm_nonneg w]
  have hden : (((n : ℝ) + 1) / 4) * (((n : ℝ) + 1) / 4) ≤
      ‖w - ((n : ℂ) + 1)‖ * ‖w + ((n : ℂ) + 1)‖ := by
    apply mul_le_mul (le_trans hq hm) (le_trans hq hp) (by positivity) (norm_nonneg _)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg w) hR.le
  calc ‖(2 : ℂ)‖ * ‖w‖ / (‖w - ((n : ℂ) + 1)‖ * ‖w + ((n : ℂ) + 1)‖)
      ≤ 2 * R / (‖w - ((n : ℂ) + 1)‖ * ‖w + ((n : ℂ) + 1)‖) :=
        div_le_div_of_nonneg_right hw2 (by positivity)
    _ ≤ 2 * R / ((((n : ℝ) + 1) / 4) * (((n : ℝ) + 1) / 4)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hden
    _ = 32 * R * (1 / ((n : ℝ) + 1) ^ 2) := by
        first | (field_simp; ring) | field_simp | ring

lemma summable_inv_succ_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- The open set on which the Mittag-Leffler tail is holomorphic for our purposes. -/
def stripBox (R : ℝ) : Set ℂ := {w : ℂ | |w.re| < 3 / 4} ∩ {w : ℂ | ‖w‖ < R}

lemma isOpen_stripBox (R : ℝ) : IsOpen (stripBox R) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)

lemma differentiableOn_cotTail (R : ℝ) : DifferentiableOn ℂ cotTail (stripBox R) := by
  show DifferentiableOn ℂ
    (fun w => ∑' n : ℕ, (1 / (w - ((n : ℂ) + 1)) + 1 / (w + ((n : ℂ) + 1)))) (stripBox R)
  refine Complex.differentiableOn_tsum_of_summable_norm
    ((summable_inv_succ_sq).mul_left (32 * R)) (fun n => ?_) (isOpen_stripBox R)
    (fun n w hw => norm_cotTail_term_le R w hw.1 hw.2 n)
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hne1 : ∀ w ∈ stripBox R, w - ((n : ℂ) + 1) ≠ 0 := by
    intro w hw h
    have hre := congrArg Complex.re h
    have h1 := abs_lt.mp (show |w.re| < 3 / 4 from hw.1)
    simp at hre
    linarith [h1.1, h1.2]
  have hne2 : ∀ w ∈ stripBox R, w + ((n : ℂ) + 1) ≠ 0 := by
    intro w hw h
    have hre := congrArg Complex.re h
    have h1 := abs_lt.mp (show |w.re| < 3 / 4 from hw.1)
    simp at hre
    linarith [h1.1, h1.2]
  refine DifferentiableOn.fun_add ?_ ?_
  · exact DifferentiableOn.fun_div (by fun_prop) (by fun_prop) hne1
  · exact DifferentiableOn.fun_div (by fun_prop) (by fun_prop) hne2

/-- `G` is holomorphic on the closed rectangle `|Re w| ≤ 1/2`, `|Im w| ≤ Im τ / 2`. -/
lemma differentiableOn_legG (hτ : 0 < L.tau.im) :
    DifferentiableOn ℂ L.legG
      (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2) ×ℂ Set.uIcc (-(L.tau.im / 2)) (L.tau.im / 2)) := by
  intro w hw
  rw [Complex.mem_reProdIm, uIcc_of_le (show (-(1 / 2) : ℝ) ≤ 1 / 2 by norm_num),
    uIcc_of_le (show -(L.tau.im / 2) ≤ L.tau.im / 2 by linarith)] at hw
  have hre : |w.re| ≤ 1 / 2 := abs_le.mpr ⟨hw.1.1, hw.1.2⟩
  have him' : |w.im| ≤ L.tau.im / 2 := abs_le.mpr ⟨hw.2.1, hw.2.2⟩
  have him : |w.im| < L.tau.im := by linarith
  have hT : DifferentiableAt ℂ (fun w => L.ω₁ * L.zetaTail (L.ω₁ * w)) w := by
    have hmem : L.ω₁ * w ∈ (L.lattice \ {0} : Set ℂ)ᶜ := L.mul_notMem_sdiff hτ w hre him
    have h1 : DifferentiableAt ℂ L.zetaTail (L.ω₁ * w) :=
      (L.differentiableOn_zetaTail _ hmem).differentiableAt
        (L.isOpen_compl_lattice_sdiff.mem_nhds hmem)
    have h2 : DifferentiableAt ℂ (fun w => L.ω₁ * w) w := by fun_prop
    exact (h1.comp w h2).const_mul L.ω₁
  have hbox : w ∈ stripBox (1 + L.tau.im) := by
    refine ⟨show |w.re| < 3 / 4 by linarith, ?_⟩
    show ‖w‖ < 1 + L.tau.im
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ < 1 + L.tau.im := by linarith
  have hS : DifferentiableAt ℂ cotTail w :=
    (differentiableOn_cotTail _ _ hbox).differentiableAt ((isOpen_stripBox _).mem_nhds hbox)
  have hlin : DifferentiableAt ℂ (fun w => L.ω₁ * L.eta₁ * w) w := by fun_prop
  exact ((hT.fun_sub hlin).fun_sub hS).differentiableWithinAt

/-! ### Continuity along horizontal lines -/

lemma continuous_legH_line (hτ : 0 < L.tau.im) (y : ℝ) (hy0 : y ≠ 0) (hy : |y| < L.tau.im) :
    Continuous (fun x : ℝ => L.legH ((x : ℂ) + y * Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hnot : L.ω₁ * ((x : ℂ) + y * Complex.I) ∉ L.lattice :=
    L.mul_notMem_of_im_ne_zero hτ _ (by simpa using hy) (by simpa using hy0)
  have hζ : ContinuousAt L.zeta (L.ω₁ * ((x : ℂ) + y * Complex.I)) :=
    ((L.differentiableOn_zeta _ hnot).differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hnot)).continuousAt
  have hin : Continuous (fun x : ℝ => L.ω₁ * ((x : ℂ) + y * Complex.I)) := by fun_prop
  have h1 : ContinuousAt (fun x : ℝ => L.zeta (L.ω₁ * ((x : ℂ) + y * Complex.I))) x :=
    ContinuousAt.comp (g := L.zeta) (f := fun x : ℝ => L.ω₁ * ((x : ℂ) + y * Complex.I))
      hζ hin.continuousAt
  have h2 : Continuous (fun x : ℝ => L.ω₁ * L.eta₁ * ((x : ℂ) + y * Complex.I)) := by fun_prop
  exact (continuousAt_const.mul h1).sub h2.continuousAt

lemma continuous_cotP_line (y : ℝ) (hy0 : y ≠ 0) :
    Continuous (fun x : ℝ => cotP ((x : ℂ) + y * Complex.I)) := by
  unfold cotP
  simp only [Complex.cot_eq_cos_div_sin]
  refine Continuous.mul continuous_const (Continuous.div₀ (by fun_prop) (by fun_prop) fun x => ?_)
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (x : ℂ) + y * Complex.I = k := by
    apply mul_left_cancel₀ hπ
    rw [hk]
    ring
  have h2 := congrArg Complex.im h1
  simp at h2
  exact hy0 h2

lemma mem_integerComplement_of_im_ne_zero (w : ℂ) (h : w.im ≠ 0) :
    w ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, rfl⟩
  simp at h

lemma mem_integerComplement_of_re_half (w : ℂ) (h : w.re = 1 / 2 ∨ w.re = -(1 / 2)) :
    w ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, rfl⟩
  simp only [Complex.intCast_re] at h
  rcases h with h | h
  · exact int_ne_half n h
  · exact int_ne_neg_half n h

/-! ### Legendre's relation -/

/-- The integral of `f` along the horizontal segment `x + iy`, `x ∈ [−1/2, 1/2]`. -/
def lineInt (f : ℂ → ℂ) (y : ℝ) : ℂ := ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f ((x : ℂ) + y * Complex.I)

/-- **Legendre's relation** `η₁ ω₂ − η₂ ω₁ = 2πi` for `Im(ω₂/ω₁) > 0`, where `ηᵢ = 2 ζ(ωᵢ/2)` are the
quasi-periods (`ζ(z + ωᵢ) = ζ(z) + ηᵢ`). This sign is the classical one; the structure
`EllipticPeriodQuadruple` of this repository records the opposite sign. -/
theorem legendre (hτ : 0 < (L.ω₂ / L.ω₁).im) :
    L.eta₁ * L.ω₂ - L.eta₂ * L.ω₁ = 2 * Real.pi * Complex.I := by
  have hτ' : 0 < L.tau.im := hτ
  have hyp0 : 0 < L.tau.im / 2 := by positivity
  have hym0 : -(L.tau.im / 2) < 0 := by linarith
  have hyp1 : |L.tau.im / 2| < L.tau.im := by rw [abs_of_pos hyp0]; linarith
  have hym1 : |-(L.tau.im / 2)| < L.tau.im := by rw [abs_neg, abs_of_pos hyp0]; linarith
  have eG : ∀ w : ℂ, w ∈ Complex.integerComplement → L.legG w = L.legH w - cotP w := by
    intro w hw
    rw [L.legH_eq w hw]
    ring
  -- (b) `∫ G = ∫ H − ∫ P` on each horizontal side
  have hGHP : ∀ y : ℝ, y ≠ 0 → |y| < L.tau.im →
      lineInt L.legG y = lineInt L.legH y - lineInt cotP y := by
    intro y hy0 hy
    unfold lineInt
    rw [intervalIntegral.integral_congr (fun x _ => eG ((x : ℂ) + y * Complex.I)
        (mem_integerComplement_of_im_ne_zero _ (by simpa using hy0))),
      intervalIntegral.integral_sub ((L.continuous_legH_line hτ' y hy0 hy).intervalIntegrable _ _)
        ((continuous_cotP_line y hy0).intervalIntegrable _ _)]
  -- (c) Cauchy's theorem on the rectangle: `∫ G` agrees on the two horizontal sides
  have hrect : lineInt L.legG (-(L.tau.im / 2)) = lineInt L.legG (L.tau.im / 2) := by
    have hR := Complex.integral_boundary_rect_eq_zero_of_differentiableOn L.legG
      ⟨-(1 / 2), -(L.tau.im / 2)⟩ ⟨1 / 2, L.tau.im / 2⟩ (L.differentiableOn_legG hτ')
    have hvert : (∫ y : ℝ in -(L.tau.im / 2)..L.tau.im / 2,
        L.legG (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in -(L.tau.im / 2)..L.tau.im / 2,
          L.legG (((-(1 / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (show -(L.tau.im / 2) ≤ L.tau.im / 2 by linarith)] at hy
      have hyt : |y| < L.tau.im := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hm : (((-(1 / 2) : ℝ) : ℂ) + y * Complex.I).re = 1 / 2 ∨
          (((-(1 / 2) : ℝ) : ℂ) + y * Complex.I).re = -(1 / 2) := Or.inr (by simp)
      have hp : (((1 / 2 : ℝ) : ℂ) + y * Complex.I).re = 1 / 2 ∨
          (((1 / 2 : ℝ) : ℂ) + y * Complex.I).re = -(1 / 2) := Or.inl (by simp)
      have him : |(((-(1 / 2) : ℝ) : ℂ) + y * Complex.I).im| < L.tau.im := by simpa using hyt
      have hshift : ((1 / 2 : ℝ) : ℂ) + y * Complex.I =
          (((-(1 / 2) : ℝ) : ℂ) + y * Complex.I) + 1 := by
        push_cast
        ring
      rw [eG _ (mem_integerComplement_of_re_half _ hp), eG _ (mem_integerComplement_of_re_half _ hm),
        hshift, L.legH_add_one _ (L.mul_notMem_of_re_eq_half hτ' _ him hm), cotP_add_one]
    try dsimp only at hR
    rw [hvert, add_sub_cancel_right, sub_eq_zero] at hR
    unfold lineInt
    exact hR
  -- (a) shifting by `τ`: `∫ H` at height `Im τ/2` is `∫ H` at height `−Im τ/2` minus `c`
  have hnot : ∀ x : ℝ,
      L.ω₁ * ((x : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I) ∉ L.lattice := fun x =>
    L.mul_notMem_of_im_ne_zero hτ' _ (by simpa using hym1) (by simpa using hym0.ne)
  have hfper : Function.Periodic
      (fun x : ℝ => L.legH ((x : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I)) 1 := by
    intro x
    dsimp only
    rw [show ((x + 1 : ℝ) : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I =
      ((x : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I) + 1 by push_cast; ring]
    exact L.legH_add_one _ (hnot x)
  have hpt : ∀ x : ℝ, L.legH ((x : ℂ) + ((L.tau.im / 2 : ℝ) : ℂ) * Complex.I) =
      (fun x : ℝ => L.legH ((x : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I)) (x - L.tau.re) -
        (L.eta₁ * L.ω₂ - L.eta₂ * L.ω₁) := by
    intro x
    dsimp only
    have e : (x : ℂ) + ((L.tau.im / 2 : ℝ) : ℂ) * Complex.I =
        (((x - L.tau.re : ℝ) : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I) + L.tau := by
      apply Complex.ext <;> simp <;> ring
    rw [e, L.legH_add_tau _ (hnot _)]
  have hshiftH : lineInt L.legH (L.tau.im / 2) =
      lineInt L.legH (-(L.tau.im / 2)) - (L.eta₁ * L.ω₂ - L.eta₂ * L.ω₁) := by
    have hfc := L.continuous_legH_line hτ' _ hym0.ne hym1
    have hi1 : IntervalIntegrable
        (fun x : ℝ => (fun x : ℝ => L.legH ((x : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I))
          (x - L.tau.re)) MeasureTheory.volume (-(1 / 2)) (1 / 2) :=
      (hfc.comp (continuous_sub_right L.tau.re)).intervalIntegrable _ _
    unfold lineInt
    rw [funext hpt, intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_comp_sub_right
        (f := fun x : ℝ => L.legH ((x : ℂ) + ((-(L.tau.im / 2) : ℝ) : ℂ) * Complex.I))]
    have hb : (1 / 2 : ℝ) - L.tau.re = (-(1 / 2) - L.tau.re) + 1 := by ring
    have hb' : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hb, hfper.intervalIntegral_add_eq (-(1 / 2) - L.tau.re) (-(1 / 2)), hb',
      intervalIntegral.integral_const]
    norm_num
  -- (d) the cotangent integrals
  have hPp : lineInt cotP (L.tau.im / 2) = -((Real.pi : ℂ) * Complex.I) :=
    integral_cotP_upper _ hyp0
  have hPm : lineInt cotP (-(L.tau.im / 2)) = (Real.pi : ℂ) * Complex.I :=
    integral_cotP_lower _ hym0
  have hGp := hGHP _ hyp0.ne' hyp1
  have hGm := hGHP _ hym0.ne hym1
  have e1 : lineInt L.legH (-(L.tau.im / 2)) - (L.eta₁ * L.ω₂ - L.eta₂ * L.ω₁) -
      lineInt cotP (L.tau.im / 2) =
      lineInt L.legH (-(L.tau.im / 2)) - lineInt cotP (-(L.tau.im / 2)) := by
    rw [← hshiftH, ← hGp, ← hGm, hrect]
  rw [hPp, hPm] at e1
  linear_combination -e1

end PeriodPair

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
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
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

/-- The period of the Tate motive `ℚ(-1)` (equivalently of `H²(ℙ¹)`, or of `H¹(𝔾_m)`): the integral
of the algebraic de Rham class `dz/z` over the generator of `H₁(ℂ^×, ℚ)`, the unit circle. -/
noncomputable def tatePeriod : ℂ := circleIntegral (fun z : ℂ => z⁻¹) 0 1

/-- The period of `ℚ(-1)` is `2πi` (Cauchy's integral `∮_{|z|=1} dz/z`). -/
theorem tatePeriod_eq : tatePeriod = 2 * Real.pi * Complex.I := by
  unfold tatePeriod
  simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) one_ne_zero

/-- **Grothendieck's period conjecture for the Tate motive `ℚ(-1)`**, in the transcendence-degree
form: the period field `ℚ(2πi)` has transcendence degree `1 = dim 𝔾_m` over `ℚ`. The motive has a
single period `tatePeriod = ∮ dz/z`, so (as for every finite family) the transcendence degree equals
the largest size of an algebraically independent subfamily; it is at most `1` automatically, and it
equals `1` exactly when the one-element family `(tatePeriod)` is algebraically independent.

What is *not* formalized (classical, see André, *Une introduction aux motifs*, §7.6 and §23): that
`ℚ(-1)` has the period matrix `(∮ dz/z)` in rational bases and motivic Galois group `𝔾_m`, of
dimension `1`. Those identifications are the definition of this proposition, not a hypothesis of
any theorem. -/
def TateMotivePeriodConjecture : Prop :=
  AlgebraicIndependent ℚ (fun _ : Fin 1 => tatePeriod)

/-- `2πi` is transcendental over `ℚ`, deduced from Lindemann's theorem `transcendental_pi`:
if `2πi` were algebraic, so would be `π = 2πi · i · (-1/2)`. -/
theorem transcendental_tatePeriod : Transcendental ℚ tatePeriod := by
  rw [tatePeriod_eq]
  intro h
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have h' := congrArg (Polynomial.eval 0) h0
      simp at h'
    · simp
  have hc : IsAlgebraic ℚ (((-1 / 2 : ℚ)) : ℂ) := isAlgebraic_ratCast ℚ (-1 / 2)
  have hπC : IsAlgebraic ℚ ((Real.pi : ℝ) : ℂ) := by
    have h3 := (h.mul hI).mul hc
    convert h3 using 1
    push_cast
    linear_combination (Real.pi : ℂ) * Complex.I_sq
  have hπ : IsAlgebraic ℚ (algebraMap ℝ ℂ Real.pi) := by simpa using hπC
  exact PiTranscendence.transcendental_pi
    ((isAlgebraic_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mp hπ)

/-- **The Grothendieck period conjecture for the Tate motive `ℚ(-1)` (or `H²(ℙ¹)`), proved.**
The statement is `TateMotivePeriodConjecture`: the period `∮_{|z|=1} dz/z` of `ℚ(-1)` is
algebraically independent over `ℚ`, i.e. `trdeg_ℚ ℚ(2πi) = 1 = dim 𝔾_m`. The proof computes the
period (`tatePeriod_eq`) and deduces the transcendence of `2πi` from Lindemann's theorem
`transcendental_pi`. No hypothesis. The identification of the motive `ℚ(-1)` with this period and
with `𝔾_m` is classical and is built into the definition (see `TateMotivePeriodConjecture`); Lean
does not contain motives.

(Before the review fix this theorem was stated as `Transcendental ℚ Real.pi`, i.e. it was
`transcendental_pi` under another name; that statement remains available as
`lindemannPiTranscendental` and `PiTranscendence.transcendental_pi`.) -/
theorem grothendieck_period_projective_line : TateMotivePeriodConjecture := by
  unfold TateMotivePeriodConjecture
  exact algebraicIndependent_unique_type_iff.mpr transcendental_tatePeriod

/-- `a • 1 = a` in `ℂ` for `a : ℚ`. -/
theorem rat_smul_one_complex (a : ℚ) : a • (1 : ℂ) = (a : ℂ) := by
  first
  | exact Rat.smul_one_eq_cast ℂ a
  | simp [Rat.smul_def]
  | simp [Algebra.smul_def]

/-- A complex number equal to a rational `q` lies in the `ℚ`-span of `1`. -/
theorem mem_rat_span_one_of_eq (α : ℂ) (q : ℚ) (e : α = q) :
    α ∈ Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) :=
  Submodule.mem_span_singleton.mpr ⟨q, by rw [rat_smul_one_complex, e]⟩

/-- `i` is not a rational multiple of `1`: the `ℚ`-span of `1` in `ℂ` is a proper subspace. Used to
show that the algebraic subspaces of the concrete models are not `⊤`. -/
theorem complex_I_notMem_rat_span_one : Complex.I ∉ Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  rw [rat_smul_one_complex] at ha
  have him := congrArg Complex.im ha
  simp at him

end GrothendieckPeriod

/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod.GPC
import GrothendieckPeriod.TateMotive
import GrothendieckPeriod.DirectSum
import GrothendieckPeriod.ClassicalBounds
import GrothendieckPeriod.PiTranscendental

/-!
# Truth Gate: the semantics lock for `paper/gpc-lean-note.tex`

For every theorem that the paper states as a numbered theorem or corollary with a Lean name there
is one lock entry `<id>`, consisting of

* `paper_claim_<id>`: an independent transcription of what the paper says, written inside the
  `PAPER TRANSCRIPTION` region below in Mathlib vocabulary only. It never mentions a constant of the
  development (`GrothendieckPeriod.*`), and it is never an alias of `formal_claim_<id>`;
* `formal_claim_<id>`: the statement of the Lean theorem, verbatim;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  by real reasoning (never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as
  `(intended_correspondence_<id>).mp` applied to the Lean theorem.

Each paper claim carries the paper's path, its sha256 and the quoted sentences it transcribes.
`scripts/verify-lock.sh` checks all of this and pins it by sha256 in `truth-gate.lock.json`.
Never edit this file or the lock to make the gate pass (see `TRUTH_GATE.md`).

What the locks say, in the paper's own terms:

* `lindemann`: π is transcendental over ℚ.
* `p1`: the period `∮_{|z|=1} dz/z` of the Tate motive ℚ(−1) is transcendental over ℚ (proved from
  `lindemann` and `tatePeriod_eq`). The identification of ℚ(−1) with this period and with `𝔾_m` is
  classical and is **not** formalized; it is the definition of `TateMotivePeriodConjecture`.
* `gpcp1` and `gpcpt`: in the non-degenerate models (de Rham space ℂ, algebraic subspace the
  ℚ-span of `1`, a proper subspace), a class with rational normalized periods is a rational
  multiple of `1`. Elementary.
* `dsum`: componentwise.
* `tateperiod`: `∮_{|z|=1} dz/z = 2πi` (Cauchy's integral, a complex integral and not a statement
  about motives).
* `legendre`: Legendre's relation `η₁ω₂ − η₂ω₁ = 2πi` for `Im(ω₂/ω₁) > 0`, for the actual quasi-periods.
* `natstep`: the arithmetic step in ℕ (`a ≤ b`, `b = 2`, `2 ≤ a` give `a = b`); not about elliptic curves.
* `p1top`, `pttop`: the algebraic subspace of each non-degenerate model, the ℚ-span of `1` in `ℂ`, is
  proper.
* `cm`: **conditional.** For every lattice with algebraic `g₂, g₃` and CM, the four actual
  (quasi-)periods have transcendence degree 2, assuming the two named hypotheses Chudnovsky's
  theorem (lower bound) and the CM upper bound, which appear as explicit premises on both sides.
-/

namespace GrothendieckPeriod.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Lindemann's theorem as the paper states it: π is transcendental over ℚ, i.e. no nonzero
polynomial with rational coefficients vanishes at π.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "$\pi$ is transcendental over $\mathbb{Q}$. In Lean, in the namespace"
@quote: "This is a complete proof with no hypothesis" -/
def paper_claim_lindemann : Prop :=
  ∀ p : Polynomial ℚ, p ≠ 0 → Polynomial.aeval Real.pi p ≠ 0

/-- The projective-line corollary, as the paper states it: the period `∮_{|z|=1} dz/z` of the Tate
motive ℚ(−1) is transcendental over ℚ, i.e. no nonzero polynomial with rational coefficients vanishes
at it. Its identification with the motive ℚ(−1) is classical and not formalized, so it is not part of
this claim.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "the period $\oint_{|z|=1}dz/z$ of $\mathbb{Q}(-1)$ is algebraically independent over $\mathbb{Q}$. In Lean:"
@quote: "The Lean statement is that the period $\oint_{|z|=1}dz/z$ is transcendental over $\mathbb{Q}$, written as the algebraic independence of the one-element family." -/
def paper_claim_p1 : Prop :=
  ∀ p : Polynomial ℚ, p ≠ 0 → Polynomial.aeval (circleIntegral (fun z : ℂ => z⁻¹) 0 1) p ≠ 0

/-- The model of `H²(ℙ¹)`: de Rham space `ℂ`, Betti space `ℚ`, pairing `(γ, α) ↦ γ α · 2πi`,
algebraic subspace the ℚ-span of the hyperplane class `1`, degree `k = 1`. The claim: every class
`α ∈ ℂ` whose periods are rational multiples of `(2πi)¹` is a rational multiple of `1`.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "Thus \lean{GPC} $X$ says that every class with rational normalized periods lies in the given subspace \lean{algebraicCycleSubspace}."
@quote: "the pairing is $(\gamma,\alpha)\mapsto\gamma\alpha\cdot 2\pi i$, and \lean{algebraicCycleSubspace} is the $\mathbb{Q}$-span of the hyperplane class $1$, a proper subspace"
@quote: "In the first two theorems a class whose periods are rational (multiples of $(2\pi i)^k$) is shown to be a rational multiple of the generator" -/
def paper_claim_gpcp1 : Prop :=
  ∀ α : ℂ, (∀ γ : ℚ, ∃ q : ℚ,
      (γ : ℂ) * α * (2 * Real.pi * Complex.I) = (q : ℂ) * (2 * Real.pi * Complex.I) ^ 1) →
    ∃ q : ℚ, α = (q : ℂ)

/-- The model of `H⁰(Spec ℚ̄)`: de Rham space `ℂ`, Betti space `ℚ`, pairing `(γ, α) ↦ γ α`,
algebraic subspace the ℚ-span of the fundamental class `1`, degree `k = 0`. Every class with rational
periods is a rational multiple of `1`.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "(de Rham space $\mathbb{C}$, Betti space $\mathbb{Q}$, pairing $(\gamma,\alpha)\mapsto\gamma\alpha$, and the $\mathbb{Q}$-span of the fundamental class $1$ as the proper subspace of algebraic classes)"
@quote: "In the first two theorems a class whose periods are rational (multiples of $(2\pi i)^k$) is shown to be a rational multiple of the generator" -/
def paper_claim_gpcpt : Prop :=
  ∀ α : ℂ, (∀ γ : ℚ, ∃ q : ℚ, (γ : ℂ) * α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ 0) →
    ∃ q : ℚ, α = (q : ℂ)

/-- Direct sums, componentwise. Take two models of degree `k`: ℚ-spaces `V₁, B₁, V₂, B₂`, pairings
`P₁, P₂` and subspaces `S₁, S₂` of classes whose periods are rational multiples of `(2πi)^k`.
If in each model every class with rational normalized periods lies in `Sᵢ`, then in the direct sum
(spaces `V₁ × V₂`, `B₁ × B₂`, pairing `P₁ γ₁ α₁ + P₂ γ₂ α₂`, subspace `S₁ × S₂`) every class with
rational normalized periods lies in `S₁ × S₂`.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "For the direct sum \lean{VarietyCohomology.directSum} of two models in the same degree, in Lean:"
@quote: "and the third is componentwise" -/
def paper_claim_dsum : Prop :=
  ∀ (k : ℕ) (V₁ B₁ V₂ B₂ : Type) [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup B₁] [Module ℚ B₁]
    [AddCommGroup V₂] [Module ℚ V₂] [AddCommGroup B₂] [Module ℚ B₂]
    (P₁ : B₁ →ₗ[ℚ] V₁ →ₗ[ℚ] ℂ) (P₂ : B₂ →ₗ[ℚ] V₂ →ₗ[ℚ] ℂ)
    (S₁ : Submodule ℚ V₁) (S₂ : Submodule ℚ V₂),
    (∀ α ∈ S₁, ∀ γ : B₁, ∃ q : ℚ, P₁ γ α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ k) →
    (∀ α ∈ S₂, ∀ γ : B₂, ∃ q : ℚ, P₂ γ α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ k) →
    (∀ α : V₁, (∀ γ : B₁, ∃ q : ℚ, P₁ γ α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ k) → α ∈ S₁) →
    (∀ α : V₂, (∀ γ : B₂, ∃ q : ℚ, P₂ γ α = (q : ℂ) * (2 * Real.pi * Complex.I) ^ k) → α ∈ S₂) →
    ∀ α : V₁ × V₂, (∀ γ : B₁ × B₂, ∃ q : ℚ,
        P₁ γ.1 α.1 + P₂ γ.2 α.2 = (q : ℂ) * (2 * Real.pi * Complex.I) ^ k) →
      α.1 ∈ S₁ ∧ α.2 ∈ S₂

/-- The paper's Weierstrass ζ-series of a lattice: `1/z + ∑'_{l ≠ 0} (1/(z − l) + 1/l + z/l²)`. -/
noncomputable def paperZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  1 / z + ∑' l : L.lattice,
    if (l : ℂ) = 0 then 0 else (1 / (z - (l : ℂ)) + 1 / (l : ℂ) + z / (l : ℂ) ^ 2)

/-- The paper's four periods `(ω₁, ω₂, η₁, η₂)` of a lattice, with `ηᵢ = 2 ζ(ωᵢ/2)`. -/
noncomputable def paperPeriods (L : PeriodPair) : Fin 4 → ℂ :=
  ![L.ω₁, L.ω₂, 2 * paperZeta L (L.ω₁ / 2), 2 * paperZeta L (L.ω₂ / 2)]

/-- The entries of `x` indexed by `s` are algebraically independent over ℚ: no nonzero polynomial
over ℚ in the variables indexed by `s` vanishes at them. -/
def paperIndep (x : Fin 4 → ℂ) (s : Finset (Fin 4)) : Prop :=
  ∀ p : MvPolynomial s ℚ, MvPolynomial.aeval (fun i : s => x i) p = 0 → p = 0

/-- The conditional CM theorem, as the paper states it. For every lattice `L` (a Mathlib
`PeriodPair`) whose invariants `g₂, g₃` are algebraic over ℚ and whose period ratio `τ = ω₂/ω₁` is
a quadratic irrationality (complex multiplication), assuming
(H1) Chudnovsky's theorem: for every lattice with algebraic invariants, some two of its four periods
are algebraically independent over ℚ, and
(H2) the CM upper bound: for every lattice with algebraic invariants and CM, no three of its four
periods are algebraically independent over ℚ,
some two of the four periods of `L` are algebraically independent and no three are.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "For every lattice with algebraic $g_2,g_3$ and complex multiplication, the theorem concludes that some two of $\omega_1,\omega_2,\eta_1,\eta_2$ are algebraically independent over $\mathbb{Q}$ and no three are."
@quote: "It takes two named hypotheses as explicit arguments:"
@quote: "The Lean proof only combines (H1) and (H2)." -/
def paper_claim_cm : Prop :=
  ∀ L : PeriodPair,
    (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval L.g₂ p = 0) →
    (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval L.g₃ p = 0) →
    (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * (L.ω₂ / L.ω₁) ^ 2 + (b : ℂ) * (L.ω₂ / L.ω₁) + (c : ℂ) = 0) →
    (∀ M : PeriodPair,
      (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval M.g₂ p = 0) →
      (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval M.g₃ p = 0) →
      ∃ s : Finset (Fin 4), s.card = 2 ∧ paperIndep (paperPeriods M) s) →
    (∀ M : PeriodPair,
      (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval M.g₂ p = 0) →
      (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval M.g₃ p = 0) →
      (∃ a b c : ℤ, a ≠ 0 ∧
        (a : ℂ) * (M.ω₂ / M.ω₁) ^ 2 + (b : ℂ) * (M.ω₂ / M.ω₁) + (c : ℂ) = 0) →
      ¬ ∃ s : Finset (Fin 4), s.card = 3 ∧ paperIndep (paperPeriods M) s) →
    (∃ s : Finset (Fin 4), s.card = 2 ∧ paperIndep (paperPeriods L) s) ∧
      ¬ ∃ s : Finset (Fin 4), s.card = 3 ∧ paperIndep (paperPeriods L) s

/-- The integral `∮_{|z|=1} dz/z` of the paper, written out as an integral over the parametrized
circle `z = e^{iθ}`, `0 ≤ θ ≤ 2π` (`dz = i e^{iθ} dθ`): it equals `2πi`.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "The integral $\oint_{|z|=1}dz/z$ equals $2\pi i$." -/
def paper_claim_tateperiod : Prop :=
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
    2 * Real.pi * Complex.I

/-- Legendre's relation, as the paper states it: for every lattice (Mathlib `PeriodPair`) with
`Im(ω₂/ω₁) > 0`, and the Weierstrass ζ-function `ζ(z) = 1/z + ∑'_{l ≠ 0} (1/(z − l) + 1/l + z/l²)` of
the lattice, the quasi-periods `ηᵢ = 2ζ(ωᵢ/2)` satisfy `η₁ω₂ − η₂ω₁ = 2πi`.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "For every lattice with $\operatorname{Im}(\omega_2/\omega_1)>0$, $\eta_1\omega_2-\eta_2\omega_1=2\pi i$." -/
def paper_claim_legendre : Prop :=
  ∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → ∀ ζ : ℂ → ℂ,
    (∀ z : ℂ, ζ z = 1 / z + ∑' l : L.lattice,
      if (l : ℂ) = 0 then 0 else (1 / (z - (l : ℂ)) + 1 / (l : ℂ) + z / (l : ℂ) ^ 2)) →
    (2 * ζ (L.ω₁ / 2)) * L.ω₂ - (2 * ζ (L.ω₂ / 2)) * L.ω₁ = 2 * Real.pi * Complex.I

/-- The arithmetic step: for natural numbers `a ≤ b` with `b = 2` and `2 ≤ a`, `a = b`.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "For natural numbers $a\le b$ with $b=2$ and $2\le a$, we have $a=b$." -/
def paper_claim_natstep : Prop :=
  ∀ a b : ℕ, a ≤ b → b = 2 → 2 ≤ a → a = b

/-- The model of `H²(ℙ¹)` is non-degenerate: the ℚ-span of `1` in `ℂ` is not the whole space, i.e.
some complex number is not a rational number.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "The $\mathbb{Q}$-span of $1$ in $\mathbb{C}$ is not the whole space, so the algebraic subspace of the model $H^2(\mathbb{P}^1)$ is proper." -/
def paper_claim_p1top : Prop :=
  ∃ z : ℂ, ∀ q : ℚ, z ≠ (q : ℂ)

/-- The model of `H⁰(Spec ℚ̄)` is non-degenerate: the ℚ-span of `1` in `ℂ` is not the whole space, i.e.
some complex number is not a rational number.
@paper: paper/gpc-lean-note.tex
@sha256: 1e16789320798b37961c8ef84a026dbeaa37e8b6055e13fcaa352fa90da55ea9
@quote: "The $\mathbb{Q}$-span of $1$ in $\mathbb{C}$ is not the whole space, so the algebraic subspace of the model $H^0(\operatorname{Spec}\Qbar)$ is proper." -/
def paper_claim_pttop : Prop :=
  ∃ z : ℂ, ∀ q : ℚ, z ≠ (q : ℂ)
-- END PAPER TRANSCRIPTION

/-! ### Formal claims: the Lean statements, verbatim -/

/-- `GrothendieckPeriod.PiTranscendence.transcendental_pi`. -/
def formal_claim_lindemann : Prop :=
  Transcendental ℚ Real.pi

/-- `GrothendieckPeriod.grothendieck_period_projective_line`. -/
def formal_claim_p1 : Prop :=
  TateMotivePeriodConjecture

/-- `GrothendieckPeriod.GPC_P1_H2`. -/
def formal_claim_gpcp1 : Prop :=
  GPC P1_H2

/-- `GrothendieckPeriod.GPC_SpecQBar_H0`. -/
def formal_claim_gpcpt : Prop :=
  GPC SpecQBar_H0

/-- `GrothendieckPeriod.GPC.directSum`, for models in `Type`. -/
def formal_claim_dsum : Prop :=
  ∀ (k : ℕ) (X Y : VarietyCohomology.{0} k), GPC X → GPC Y → GPC (X.directSum Y)

/-- `GrothendieckPeriod.GPC_CM_elliptic_curve`. -/
def formal_claim_cm : Prop :=
  ∀ (L : PeriodPair), IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → HasComplexMultiplication L →
    ChudnovskyTheorem → CMPeriodUpperBound → EllipticPeriodConjecture L 2

/-- `GrothendieckPeriod.tatePeriod_eq`. -/
def formal_claim_tateperiod : Prop :=
  tatePeriod = 2 * Real.pi * Complex.I

/-- `GrothendieckPeriod.periodTuple_legendre`. -/
def formal_claim_legendre : Prop :=
  ∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im →
    periodTuple L 2 * periodTuple L 1 - periodTuple L 3 * periodTuple L 0 =
      2 * Real.pi * Complex.I

/-- `GrothendieckPeriod.CMEllipticMotiveData.trdeg_eq_galoisDim`. -/
def formal_claim_natstep : Prop :=
  ∀ E : CMEllipticMotiveData, GrothendieckPeriodConjecture E.toMotivicPeriodData

/-- `GrothendieckPeriod.P1_H2_algebraicCycleSubspace_ne_top`. -/
def formal_claim_p1top : Prop :=
  P1_H2.algebraicCycleSubspace ≠ ⊤

/-- `GrothendieckPeriod.SpecQBar_H0_algebraicCycleSubspace_ne_top`. -/
def formal_claim_pttop : Prop :=
  SpecQBar_H0.algebraicCycleSubspace ≠ ⊤

/-! ### Helper lemmas for the correspondences (outside the transcription region) -/

theorem tate_circleIntegral_param :
    circleIntegral (fun z : ℂ => z⁻¹) 0 1 =
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
  unfold circleIntegral
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  simp [deriv_circleMap, circleMap]

theorem span_one_ne_top_iff_exists_not_rat :
    Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) ≠ ⊤ ↔ ∃ z : ℂ, ∀ q : ℚ, z ≠ (q : ℂ) := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    apply h
    rw [eq_top_iff]
    intro z _
    obtain ⟨q, hq⟩ := hne z
    exact mem_rat_span_one_of_eq z q hq
  · rintro ⟨z, hz⟩ htop
    have hzmem : z ∈ Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzmem
    rw [rat_smul_one_complex] at ha
    exact hz a ha.symm

/-! ### Intended correspondences (both directions, real reasoning) -/

theorem intended_correspondence_lindemann : formal_claim_lindemann ↔ paper_claim_lindemann := by
  unfold formal_claim_lindemann paper_claim_lindemann
  constructor
  · intro h p hp hroot
    exact h ⟨p, hp, hroot⟩
  · rintro h ⟨p, hp, hroot⟩
    exact h p hp hroot

theorem intended_correspondence_p1 : formal_claim_p1 ↔ paper_claim_p1 := by
  unfold formal_claim_p1 paper_claim_p1 TateMotivePeriodConjecture
  constructor
  · intro h p hp hroot
    exact (algebraicIndependent_unique_type_iff.mp h) ⟨p, hp, hroot⟩
  · intro h
    refine algebraicIndependent_unique_type_iff.mpr ?_
    rintro ⟨p, hp, hroot⟩
    exact h p hp hroot

theorem intended_correspondence_gpcp1 : formal_claim_gpcp1 ↔ paper_claim_gpcp1 := by
  unfold formal_claim_gpcp1 paper_claim_gpcp1
  constructor
  · intro h α hα
    have hmem : α ∈ Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) := h α hα
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨a, by rw [← ha, rat_smul_one_complex]⟩
  · intro h α hα
    obtain ⟨q, hq⟩ := h α hα
    exact mem_rat_span_one_of_eq α q hq

theorem intended_correspondence_gpcpt : formal_claim_gpcpt ↔ paper_claim_gpcpt := by
  unfold formal_claim_gpcpt paper_claim_gpcpt
  constructor
  · intro h α hα
    have hmem : α ∈ Submodule.span ℚ ({(1 : ℂ)} : Set ℂ) := h α hα
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨a, by rw [← ha, rat_smul_one_complex]⟩
  · intro h α hα
    obtain ⟨q, hq⟩ := h α hα
    exact mem_rat_span_one_of_eq α q hq

theorem intended_correspondence_dsum : formal_claim_dsum ↔ paper_claim_dsum := by
  unfold formal_claim_dsum paper_claim_dsum
  constructor
  · intro hF k V₁ B₁ V₂ B₂ _ _ _ _ _ _ _ _ P₁ P₂ S₁ S₂ hc₁ hc₂ hg₁ hg₂ α hα
    let X : VarietyCohomology.{0} k :=
      { H_dR := V₁, H_Betti := B₁, periodPairing := P₁, algebraicCycleSubspace := S₁,
        cycle_periods_rational := hc₁ }
    let Y : VarietyCohomology.{0} k :=
      { H_dR := V₂, H_Betti := B₂, periodPairing := P₂, algebraicCycleSubspace := S₂,
        cycle_periods_rational := hc₂ }
    exact Submodule.mem_prod.mp (hF k X Y hg₁ hg₂ α hα)
  · intro hP k X Y hX hY α hα
    exact Submodule.mem_prod.mpr
      (hP k X.H_dR X.H_Betti Y.H_dR Y.H_Betti X.periodPairing Y.periodPairing
        X.algebraicCycleSubspace Y.algebraicCycleSubspace
        X.cycle_periods_rational Y.cycle_periods_rational hX hY α hα)

theorem intended_correspondence_cm : formal_claim_cm ↔ paper_claim_cm := by
  unfold formal_claim_cm paper_claim_cm
  simp only [ChudnovskyTheorem, CMPeriodUpperBound, EllipticPeriodConjecture,
    HasAlgebraicallyIndependentSubset, paperIndep, algebraicIndependent_iff]
  constructor
  · intro h L h₂ h₃ hcm hch hup
    exact h L h₂ h₃ hcm hch hup
  · intro h L h₂ h₃ hcm hch hup
    exact h L h₂ h₃ hcm hch hup

theorem intended_correspondence_tateperiod : formal_claim_tateperiod ↔ paper_claim_tateperiod := by
  unfold formal_claim_tateperiod paper_claim_tateperiod tatePeriod
  constructor
  · intro h
    rw [← tate_circleIntegral_param]
    exact h
  · intro h
    rw [tate_circleIntegral_param]
    exact h

theorem intended_correspondence_legendre : formal_claim_legendre ↔ paper_claim_legendre := by
  unfold formal_claim_legendre paper_claim_legendre
  constructor
  · intro h L hL ζ hζ
    have hz : ζ = weierstrassZeta L := funext fun z => hζ z
    subst hz
    simpa [periodTuple, quasiPeriod₁, quasiPeriod₂] using h L hL
  · intro h L hL
    have := h L hL (weierstrassZeta L) (fun z => rfl)
    simpa [periodTuple, quasiPeriod₁, quasiPeriod₂] using this

theorem intended_correspondence_natstep : formal_claim_natstep ↔ paper_claim_natstep := by
  unfold formal_claim_natstep paper_claim_natstep
  constructor
  · intro h a b hab hb ha
    exact h ⟨⟨a, b, hab⟩, hb, ha⟩
  · intro h E
    exact h E.trdegOverQ E.galoisDim E.trdeg_le_galoisDim E.cm_galois_dim
      E.chudnovsky_lower_bound

theorem intended_correspondence_p1top : formal_claim_p1top ↔ paper_claim_p1top := by
  unfold formal_claim_p1top paper_claim_p1top
  constructor
  · intro h
    refine span_one_ne_top_iff_exists_not_rat.mp ?_
    intro htop
    exact h htop
  · intro h htop
    exact span_one_ne_top_iff_exists_not_rat.mpr h htop

theorem intended_correspondence_pttop : formal_claim_pttop ↔ paper_claim_pttop := by
  unfold formal_claim_pttop paper_claim_pttop
  constructor
  · intro h
    refine span_one_ne_top_iff_exists_not_rat.mp ?_
    intro htop
    exact h htop
  · intro h htop
    exact span_one_ne_top_iff_exists_not_rat.mpr h htop

/-! ### Public locked theorems: each paper claim, obtained only through its correspondence -/

theorem transcendental_pi_locked : paper_claim_lindemann :=
  (intended_correspondence_lindemann).mp GrothendieckPeriod.PiTranscendence.transcendental_pi

theorem grothendieck_period_projective_line_locked : paper_claim_p1 :=
  (intended_correspondence_p1).mp GrothendieckPeriod.grothendieck_period_projective_line

theorem GPC_P1_H2_locked : paper_claim_gpcp1 :=
  (intended_correspondence_gpcp1).mp GrothendieckPeriod.GPC_P1_H2

theorem GPC_SpecQBar_H0_locked : paper_claim_gpcpt :=
  (intended_correspondence_gpcpt).mp GrothendieckPeriod.GPC_SpecQBar_H0

theorem directSum_locked : paper_claim_dsum :=
  (intended_correspondence_dsum).mp (fun k X Y => @GrothendieckPeriod.GPC.directSum k X Y)

theorem GPC_CM_elliptic_curve_locked : paper_claim_cm :=
  (intended_correspondence_cm).mp GrothendieckPeriod.GPC_CM_elliptic_curve

theorem tatePeriod_eq_locked : paper_claim_tateperiod :=
  (intended_correspondence_tateperiod).mp GrothendieckPeriod.tatePeriod_eq

theorem periodTuple_legendre_locked : paper_claim_legendre :=
  (intended_correspondence_legendre).mp GrothendieckPeriod.periodTuple_legendre

theorem trdeg_eq_galoisDim_locked : paper_claim_natstep :=
  (intended_correspondence_natstep).mp GrothendieckPeriod.CMEllipticMotiveData.trdeg_eq_galoisDim

theorem P1_H2_algebraicCycleSubspace_ne_top_locked : paper_claim_p1top :=
  (intended_correspondence_p1top).mp GrothendieckPeriod.P1_H2_algebraicCycleSubspace_ne_top

theorem SpecQBar_H0_algebraicCycleSubspace_ne_top_locked : paper_claim_pttop :=
  (intended_correspondence_pttop).mp GrothendieckPeriod.SpecQBar_H0_algebraicCycleSubspace_ne_top

end GrothendieckPeriod.Semantics

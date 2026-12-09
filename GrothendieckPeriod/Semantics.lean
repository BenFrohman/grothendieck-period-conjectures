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

* `lindemann` and `p1`: π is transcendental over ℚ. For `grothendieck_period_projective_line`
  this is literally the whole Lean statement; the identification with the period conjecture for
  the Tate motive ℚ(−1) is classical and is **not** formalized.
* `gpcp1` and `gpcpt`: true because the algebraic subspace of the model is `⊤`; trivial.
* `dsum`: componentwise.
* `cm`: arithmetic in ℕ. Nothing in Lean ties `trdegOverQ` or `galoisDim` to periods.
-/

namespace GrothendieckPeriod.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Lindemann's theorem as the paper states it: π is transcendental over ℚ, i.e. no nonzero
polynomial with rational coefficients vanishes at π.
@paper: paper/gpc-lean-note.tex
@sha256: 5cea7c96186444bb8edac411c8924475251cb64bd7d970253897b752f21c8c9b
@quote: "$\pi$ is transcendental over $\mathbb{Q}$. In Lean, in the namespace"
@quote: "This is a complete proof with no hypothesis" -/
def paper_claim_lindemann : Prop :=
  ∀ p : Polynomial ℚ, p ≠ 0 → Polynomial.aeval Real.pi p ≠ 0

/-- The projective-line corollary, as the paper says it is formalized: the Lean statement is the
transcendence of π, i.e. no rational linear combination `∑_{i ≤ n} cᵢ πⁱ` with `cₙ ≠ 0` vanishes.
Its identification with the period conjecture for ℚ(−1) is classical and not formalized, so it is
not part of this claim.
@paper: paper/gpc-lean-note.tex
@sha256: 5cea7c96186444bb8edac411c8924475251cb64bd7d970253897b752f21c8c9b
@quote: "The Lean statement is the transcendence of $\pi$."
@quote: "Its identification with the period conjecture for $\mathbb{Q}(-1)$ is the argument of Section~\ref{sec:background}, which is classical and is not formalized" -/
def paper_claim_p1 : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℚ), c n ≠ 0 →
    ∑ i ∈ Finset.range (n + 1), (c i : ℝ) * Real.pi ^ i ≠ 0

/-- The model of `H²(ℙ¹)`: de Rham and Betti spaces `ℚ`, pairing `(γ, α) ↦ γ α · 2πi`, algebraic
subspace the whole space `⊤`, degree `k = 1`. The claim: every class whose periods are rational
multiples of `(2πi)¹` lies in the algebraic subspace. It holds because the subspace is `⊤`.
@paper: paper/gpc-lean-note.tex
@sha256: 5cea7c96186444bb8edac411c8924475251cb64bd7d970253897b752f21c8c9b
@quote: "Thus \lean{GPC} $X$ says that every class with rational normalized periods lies in the given subspace \lean{algebraicCycleSubspace}."
@quote: "with pairing $(\gamma,\alpha)\mapsto\gamma\alpha\cdot 2\pi i$ and \lean{algebraicCycleSubspace} equal to the whole space $\top$"
@quote: "the first two hold because the algebraic subspace was chosen to be $\top$" -/
def paper_claim_gpcp1 : Prop :=
  ∀ α : ℚ, (∀ γ : ℚ, ∃ q : ℚ,
      (γ : ℂ) * (α : ℂ) * (2 * Real.pi * Complex.I) = (q : ℂ) * (2 * Real.pi * Complex.I) ^ 1) →
    α ∈ (⊤ : Submodule ℚ ℚ)

/-- The model of `H⁰(Spec ℚ̄)`: spaces `ℚ`, pairing `(γ, α) ↦ γ α`, algebraic subspace `⊤`,
degree `k = 0`. Every class with rational periods lies in the algebraic subspace (trivially).
@paper: paper/gpc-lean-note.tex
@sha256: 5cea7c96186444bb8edac411c8924475251cb64bd7d970253897b752f21c8c9b
@quote: "(pairing $(\gamma,\alpha)\mapsto\gamma\alpha$, again with $\top$ as the subspace of algebraic classes)"
@quote: "the first two hold because the algebraic subspace was chosen to be $\top$" -/
def paper_claim_gpcpt : Prop :=
  ∀ α : ℚ, (∀ γ : ℚ, ∃ q : ℚ, (γ : ℂ) * (α : ℂ) = (q : ℂ) * (2 * Real.pi * Complex.I) ^ 0) →
    α ∈ (⊤ : Submodule ℚ ℚ)

/-- Direct sums, componentwise. Take two models of degree `k`: ℚ-spaces `V₁, B₁, V₂, B₂`, pairings
`P₁, P₂` and subspaces `S₁, S₂` of classes whose periods are rational multiples of `(2πi)^k`.
If in each model every class with rational normalized periods lies in `Sᵢ`, then in the direct sum
(spaces `V₁ × V₂`, `B₁ × B₂`, pairing `P₁ γ₁ α₁ + P₂ γ₂ α₂`, subspace `S₁ × S₂`) every class with
rational normalized periods lies in `S₁ × S₂`.
@paper: paper/gpc-lean-note.tex
@sha256: 5cea7c96186444bb8edac411c8924475251cb64bd7d970253897b752f21c8c9b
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

/-- The conditional CM deduction, as the paper says it is formalized: arithmetic in ℕ. With
`a = trdegOverQ` and `b = galoisDim` (plain natural numbers, tied to no periods), from `a ≤ b`
(H1, an input), `b = 2` (H2, an input) and `2 ≤ a` (H3, an input) it concludes `a = b`.
@paper: paper/gpc-lean-note.tex
@sha256: 5cea7c96186444bb8edac411c8924475251cb64bd7d970253897b752f21c8c9b
@quote: "The Lean proof is arithmetic in $\mathbb{N}$: from $a\le b$, $b=2$ and $2\le a$ it concludes $a=b$."
@quote: "nothing in Lean connects them to the periods of any elliptic curve" -/
def paper_claim_cm : Prop :=
  ∀ a b : ℕ, a ≤ b → b = 2 → 2 ≤ a → a = b
-- END PAPER TRANSCRIPTION

/-! ### Formal claims: the Lean statements, verbatim -/

/-- `GrothendieckPeriod.PiTranscendence.transcendental_pi`. -/
def formal_claim_lindemann : Prop :=
  Transcendental ℚ Real.pi

/-- `GrothendieckPeriod.grothendieck_period_projective_line`. -/
def formal_claim_p1 : Prop :=
  Transcendental ℚ Real.pi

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
  ∀ E : CMEllipticMotiveData, GrothendieckPeriodConjecture E.toMotivicPeriodData

/-! ### Intended correspondences (both directions, real reasoning) -/

theorem intended_correspondence_lindemann : formal_claim_lindemann ↔ paper_claim_lindemann := by
  unfold formal_claim_lindemann paper_claim_lindemann
  constructor
  · intro h p hp hroot
    exact h ⟨p, hp, hroot⟩
  · rintro h ⟨p, hp, hroot⟩
    exact h p hp hroot

theorem intended_correspondence_p1 : formal_claim_p1 ↔ paper_claim_p1 := by
  unfold formal_claim_p1 paper_claim_p1
  constructor
  · intro h n c hc hsum
    apply h
    refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.C (c i) * Polynomial.X ^ i, ?_, ?_⟩
    · intro h0
      have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff n) h0
      exact hc (by simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow] using hcoeff)
    · simpa only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_ratCast]
        using hsum
  · rintro h ⟨p, hp, hroot⟩
    apply h p.natDegree (fun i => p.coeff i) (Polynomial.leadingCoeff_ne_zero.mpr hp)
    rw [Polynomial.aeval_eq_sum_range] at hroot
    simpa only [Algebra.smul_def, eq_ratCast] using hroot

theorem intended_correspondence_gpcp1 : formal_claim_gpcp1 ↔ paper_claim_gpcp1 := by
  unfold formal_claim_gpcp1 paper_claim_gpcp1
  constructor
  · intro _ α _
    exact Submodule.mem_top
  · intro _ α _
    show α ∈ (⊤ : Submodule ℚ ℚ)
    exact Submodule.mem_top

theorem intended_correspondence_gpcpt : formal_claim_gpcpt ↔ paper_claim_gpcpt := by
  unfold formal_claim_gpcpt paper_claim_gpcpt
  constructor
  · intro _ α _
    exact Submodule.mem_top
  · intro _ α _
    show α ∈ (⊤ : Submodule ℚ ℚ)
    exact Submodule.mem_top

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
  constructor
  · intro h a b h₁ h₂ h₃
    exact h { trdegOverQ := a, galoisDim := b, trdeg_le_galoisDim := h₁,
              cm_galois_dim := h₂, chudnovsky_lower_bound := h₃ }
  · intro h E
    exact h E.trdegOverQ E.galoisDim E.trdeg_le_galoisDim E.cm_galois_dim E.chudnovsky_lower_bound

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

end GrothendieckPeriod.Semantics

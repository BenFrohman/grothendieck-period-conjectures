/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import GrothendieckPeriod.GPC
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import GrothendieckPeriod.EllipticLegendre

/-!
# Classical Transcendence Results & CM Elliptic Curves

This module records:
1. EllipticPeriodQuadruple: The periods (ω₁, ω₂) and quasi-periods (η₁, η₂)
   of an elliptic curve E defined over ℚ̄ (satisfying Legendre's relation
   ω₁ η₂ - ω₂ η₁ = 2πi).
2. ChudnovskyBound / chudnovsky_elliptic_periods: Chudnovsky's theorem (1976) that
   trdeg_ℚ ℚ(ω₁, ω₂, η₁, η₂) ≥ 2, recorded as a named hypothesis (it depends on
   Schneider–Lang / Gelfond–Schneider methods not in Mathlib) and NOT proved here.
   `EllipticPeriodQuadruple` does not encode "E is defined over ℚ̄", so the bound cannot be
   stated for every quadruple: it is a hypothesis on the quadruple at hand.
3. MotivicPeriodData / CMEllipticMotiveData / CMEllipticMotiveData.trdeg_eq_galoisDim: the
   bookkeeping step in ℕ (from trdeg ≤ dim G_mot = 2 and 2 ≤ trdeg conclude trdeg = dim G_mot). The
   numbers are plain naturals tied to no periods; this is arithmetic only.
4. The faithful CM statement. `weierstrassZeta`, `quasiPeriod₁/₂` and `periodTuple` are the actual
   (quasi-)periods of a Mathlib `PeriodPair`; they agree with the stage-1 `PeriodPair.zeta`,
   `PeriodPair.eta₁/₂` (`quasiPeriod₁_eq_eta₁`, `quasiPeriod₂_eq_eta₂`), so Legendre's relation
   holds for them (`periodTuple_legendre`, proved). `GPC_CM_elliptic_curve` proves the period
   conjecture `EllipticPeriodConjecture L 2` (trdeg_ℚ ℚ(ω₁, ω₂, η₁, η₂) = 2) for every CM lattice
   with algebraic `g₂, g₃`, **conditional** on two named hypotheses passed as explicit arguments:
   `ChudnovskyTheorem` (lower bound) and `CMPeriodUpperBound` (upper bound). Neither is proved here.
-/

namespace GrothendieckPeriod

/-- Period and quasi-period data (ω₁, ω₂, η₁, η₂) of a Weierstrass elliptic
curve y² = 4x³ - g₂ x - g₃ with g₂, g₃ ∈ ℚ̄. -/
structure EllipticPeriodQuadruple where
  ω₁ : ℂ
  ω₂ : ℂ
  η₁ : ℂ
  η₂ : ℂ
  /-- Legendre's period relation ω₁ η₂ - ω₂ η₁ = 2πi. -/
  legendre_relation : ω₁ * η₂ - ω₂ * η₁ = 2 * Real.pi * Complex.I

/-- Helper predicate: a finite family of complex numbers contains a subset of
size r that is algebraically independent over ℚ. -/
def HasAlgebraicallyIndependentSubset {ι : Type*} (f : ι → ℂ) (r : ℕ) : Prop :=
  ∃ (s : Finset ι), s.card = r ∧ AlgebraicIndependent ℚ (fun i : s => f i.1)

/-- Convert an EllipticPeriodQuadruple into a 4-tuple Fin 4 → ℂ. -/
def EllipticPeriodQuadruple.toTuple (E : EllipticPeriodQuadruple) : Fin 4 → ℂ
  | 0 => E.ω₁
  | 1 => E.ω₂
  | 2 => E.η₁
  | 3 => E.η₂

/-- **Chudnovsky's Theorem (1976)**, as a named hypothesis on one quadruple:
for an elliptic curve E defined over ℚ̄, the field ℚ(ω₁, ω₂, η₁, η₂) has transcendence
degree at least 2 over ℚ. Not proved here (Schneider–Lang methods are not in Mathlib). -/
def ChudnovskyBound (E : EllipticPeriodQuadruple) : Prop :=
  HasAlgebraicallyIndependentSubset E.toTuple 2

/-- Chudnovsky's bound, **conditional** on the explicit hypothesis `hE`. -/
theorem chudnovsky_elliptic_periods (E : EllipticPeriodQuadruple) (hE : ChudnovskyBound E) :
    HasAlgebraicallyIndependentSubset E.toTuple 2 :=
  hE

/-- Period-torsor data of a motive: the transcendence degree of its period field over ℚ, the
dimension of its motivic Galois group, and the torsor upper bound trdeg ≤ dim G_mot
(André), taken as a field of the structure. The `Tannakian` module that originally held this
interface was never committed; this records only what `GPC_CM_elliptic_curve` uses. -/
structure MotivicPeriodData where
  trdegOverQ : ℕ
  galoisDim : ℕ
  trdeg_le_galoisDim : trdegOverQ ≤ galoisDim

/-- Grothendieck's period conjecture for the motive: trdeg_ℚ(periods) = dim G_mot. -/
def GrothendieckPeriodConjecture (M : MotivicPeriodData) : Prop :=
  M.trdegOverQ = M.galoisDim

/-- Tannakian period package for a CM elliptic curve E over ℚ̄:
its motivic Galois group is a 2-dimensional torus galoisDim = 2),
and Chudnovsky's theorem guarantees 2 ≤ trdegOverQ. -/
structure CMEllipticMotiveData extends MotivicPeriodData where
  cm_galois_dim : galoisDim = 2
  chudnovsky_lower_bound : 2 ≤ trdegOverQ

/-- **The ℕ bookkeeping step only** (formerly the statement of `GPC_CM_elliptic_curve`): from the
structure fields `trdeg_le_galoisDim` (trdeg ≤ dim G_mot), `cm_galois_dim` (dim G_mot = 2) and
`chudnovsky_lower_bound` (2 ≤ trdeg), conclude trdeg = dim G_mot. All three are inputs, and the
numbers are not tied to any periods; this is arithmetic in ℕ, not the CM case of the conjecture.
The faithful CM statement is `GPC_CM_elliptic_curve` below. -/
theorem CMEllipticMotiveData.trdeg_eq_galoisDim (E : CMEllipticMotiveData) :
    GrothendieckPeriodConjecture E.toMotivicPeriodData := by
  unfold GrothendieckPeriodConjecture
  have h_upper : E.trdegOverQ ≤ 2 := E.cm_galois_dim ▸ E.trdeg_le_galoisDim
  have h_exact : E.trdegOverQ = 2 := le_antisymm h_upper E.chudnovsky_lower_bound
  rw [h_exact, E.cm_galois_dim]

/-! ### Chudnovsky's theorem: the faithful statement

`ChudnovskyBound E` above is a hypothesis on one abstract quadruple and cannot be proved as a
statement about *every* `EllipticPeriodQuadruple` (that version is false: ω₁ = 2πi, η₂ = 1,
ω₂ = η₁ = 0 satisfies Legendre's relation but has transcendence degree 1). The faithful statement
is about the actual periods and quasi-periods of a lattice with algebraic invariants. It uses
Mathlib's `PeriodPair`, its lattice, and its invariants `g₂ = 60 G₄`, `g₃ = 140 G₆`. -/

/-- The Weierstrass ζ-function of the period lattice `Λ` of `L`:
`ζ(z) = 1/z + ∑'_{l ∈ Λ, l ≠ 0} (1/(z - l) + 1/l + z/l²)` (the series converges absolutely). -/
noncomputable def weierstrassZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  1 / z + ∑' l : L.lattice,
    if (l : ℂ) = 0 then 0 else (1 / (z - (l : ℂ)) + 1 / (l : ℂ) + z / (l : ℂ) ^ 2)

/-- The quasi-period `η₁ = 2 ζ(ω₁/2)`, so that `ζ(z + ω₁) = ζ(z) + η₁`. -/
noncomputable def quasiPeriod₁ (L : PeriodPair) : ℂ := 2 * weierstrassZeta L (L.ω₁ / 2)

/-- The quasi-period `η₂ = 2 ζ(ω₂/2)`, so that `ζ(z + ω₂) = ζ(z) + η₂`. -/
noncomputable def quasiPeriod₂ (L : PeriodPair) : ℂ := 2 * weierstrassZeta L (L.ω₂ / 2)

/-- The four numbers `(ω₁, ω₂, η₁, η₂)` of the lattice `L`. -/
noncomputable def periodTuple (L : PeriodPair) : Fin 4 → ℂ :=
  ![L.ω₁, L.ω₂, quasiPeriod₁ L, quasiPeriod₂ L]

/-- **Chudnovsky's theorem (1976), faithful statement.** For every lattice whose invariants
`g₂, g₃` are algebraic (equivalently, the elliptic curve `y² = 4x³ - g₂x - g₃` is defined over
`ℚ̄`), the field `ℚ(ω₁, ω₂, η₁, η₂)` has transcendence degree at least 2 over `ℚ`.

**Hypothesis (named, not proved).** This is a theorem of the literature (G. V. Chudnovsky,
1976–1984). It is stated here and **not proved in Lean**. The Weierstrass ζ-function, its
quasi-periodicity and Legendre's relation are now proved in this repository (stage 1); the
σ-function and the Schneider–Lang/Gelfond-type auxiliary-function argument with multiplicity
estimates are not. The only theorem that uses it is `GPC_CM_elliptic_curve`, which takes it as an
explicit argument. -/
def ChudnovskyTheorem : Prop :=
  ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
    HasAlgebraicallyIndependentSubset (periodTuple L) 2

/-! ### The faithful CM statement -/

/-- The classical three-term ζ-series agrees with the stage-1 `PeriodPair.zeta` off the lattice. -/
theorem weierstrassZeta_eq_zeta (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    weierstrassZeta L z = L.zeta z := by
  unfold weierstrassZeta PeriodPair.zeta
  congr 1
  refine tsum_congr fun l => ?_
  by_cases hl : (l : ℂ) = 0
  · simp [PeriodPair.zetaTerm, hl]
  · have hzl : z ≠ (l : ℂ) := fun h => hz (by rw [h]; exact l.2)
    rw [if_neg hl, L.zetaTerm_eq l z hl hzl]

/-- `quasiPeriod₁` is the stage-1 quasi-period `η₁`, so `ζ(z + ω₁) = ζ(z) + quasiPeriod₁ L`. -/
theorem quasiPeriod₁_eq_eta₁ (L : PeriodPair) : quasiPeriod₁ L = L.eta₁ := by
  unfold quasiPeriod₁ PeriodPair.eta₁
  rw [weierstrassZeta_eq_zeta L _ L.ω₁_div_two_notMem_lattice]

/-- `quasiPeriod₂` is the stage-1 quasi-period `η₂`, so `ζ(z + ω₂) = ζ(z) + quasiPeriod₂ L`. -/
theorem quasiPeriod₂_eq_eta₂ (L : PeriodPair) : quasiPeriod₂ L = L.eta₂ := by
  unfold quasiPeriod₂ PeriodPair.eta₂
  rw [weierstrassZeta_eq_zeta L _ L.ω₂_div_two_notMem_lattice]

/-- **Legendre's relation for `periodTuple`** (proved, from stage 1): `η₁ω₂ − η₂ω₁ = 2πi` when
`Im(ω₂/ω₁) > 0`. In particular `2πi` lies in the field generated by the four periods. -/
theorem periodTuple_legendre (L : PeriodPair) (hτ : 0 < (L.ω₂ / L.ω₁).im) :
    periodTuple L 2 * periodTuple L 1 - periodTuple L 3 * periodTuple L 0 =
      2 * Real.pi * Complex.I := by
  have h := L.legendre hτ
  rw [← quasiPeriod₁_eq_eta₁, ← quasiPeriod₂_eq_eta₂] at h
  first
  | exact h
  | simpa [periodTuple] using h

/-- **Complex multiplication** (a definition, not a hypothesis): the period ratio `τ = ω₂/ω₁` is a
quadratic irrationality, i.e. satisfies `aτ² + bτ + c = 0` with integers `a ≠ 0`. Since `τ ∉ ℝ` for
a `PeriodPair`, this says `τ` is imaginary quadratic, equivalently `End(E) ⊗ ℚ` is an imaginary
quadratic field. -/
def HasComplexMultiplication (L : PeriodPair) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * (L.ω₂ / L.ω₁) ^ 2 + (b : ℂ) * (L.ω₂ / L.ω₁) + (c : ℂ) = 0

/-- **Hypothesis (named, not proved): the upper bound for CM curves.** For every lattice with
algebraic `g₂, g₃` and complex multiplication, no three of `ω₁, ω₂, η₁, η₂` are algebraically
independent over `ℚ`, i.e. `trdeg_ℚ ℚ(ω₁, ω₂, η₁, η₂) ≤ 2 = dim G_mot(H¹(E))`. Classical (the
torsor bound of André, *Une introduction aux motifs*, §23, for the CM torus of dimension 2;
concretely, `τ` is algebraic and Masser's relation makes `η₁, η₂` algebraic over
`ℚ̄(ω₁, π)`). Not formalized. -/
def CMPeriodUpperBound : Prop :=
  ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → HasComplexMultiplication L →
    ¬ HasAlgebraicallyIndependentSubset (periodTuple L) 3

/-- Grothendieck's period conjecture for `H¹` of the elliptic curve of `L`, with motivic Galois group
of dimension `d`: `trdeg_ℚ ℚ(ω₁, ω₂, η₁, η₂) = d`, written as "some `d` of the four periods are
algebraically independent and no `d + 1` are" (for a finite family this is the transcendence
degree). By `periodTuple_legendre` the period field contains `2πi`. -/
def EllipticPeriodConjecture (L : PeriodPair) (d : ℕ) : Prop :=
  HasAlgebraicallyIndependentSubset (periodTuple L) d ∧
    ¬ HasAlgebraicallyIndependentSubset (periodTuple L) (d + 1)

/-- **CM elliptic curves, conditional** on the two named hypotheses `ChudnovskyTheorem` (lower bound
`trdeg ≥ 2`) and `CMPeriodUpperBound` (upper bound `trdeg ≤ 2`), passed as explicit arguments: for
every lattice `L` with algebraic `g₂, g₃` and complex multiplication, the four actual periods and
quasi-periods `(ω₁, ω₂, η₁, η₂)` of `L` have transcendence degree exactly `2 = dim G_mot`.
Neither hypothesis is proved in this repository, so this is **not** an unconditional proof of the
CM case. -/
theorem GPC_CM_elliptic_curve (L : PeriodPair) (hg₂ : IsAlgebraic ℚ L.g₂)
    (hg₃ : IsAlgebraic ℚ L.g₃) (hCM : HasComplexMultiplication L)
    (hChud : ChudnovskyTheorem) (hUpper : CMPeriodUpperBound) :
    EllipticPeriodConjecture L 2 :=
  ⟨hChud L hg₂ hg₃, hUpper L hg₂ hg₃ hCM⟩

end GrothendieckPeriod

# Grothendieck Period Conjectures in Lean 4

[![Kernel certificate](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/lean-header.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25069767.svg)](https://doi.org/10.5281/zenodo.25069767) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

Formalization in **Lean 4** (v4.36.0) and **Mathlib** of a cohomological model of **Bost–Charles's $\mathrm{GPC}^k(X)$**, a complete proof of **Lindemann's theorem** and of the transcendence of the period `∮ dz/z = 2πi` of the Tate motive ℚ(−1), and a *conditional* statement of the period conjecture for CM elliptic curves (conditional on two named hypotheses that are **not proved**). The **Grothendieck period conjecture is not proved here**, in general or for any motive beyond what is listed below.

**Status.** There is no `sorry` and no custom axiom; every audited declaration uses at most `propext`, `Classical.choice`, `Quot.sound`.

- **Proved outright:** Lindemann's theorem `transcendental_pi : Transcendental ℚ Real.pi` (`GrothendieckPeriod/PiTranscendental.lean`, no hypotheses).
- **Proved outright:** `grothendieck_period_projective_line : TateMotivePeriodConjecture`, i.e. the period `tatePeriod = ∮_{|z|=1} dz/z` of the Tate motive ℚ(−1) is algebraically independent over ℚ (trdeg ℚ(2πi) = 1 = dim 𝔾_m). The proof computes `tatePeriod = 2πi` (`tatePeriod_eq`) and deduces its transcendence from `transcendental_pi`. The identification of the motive ℚ(−1) with this period and with 𝔾_m is classical and is **not formalized**: it is the definition of `TateMotivePeriodConjecture` (Lean has no motives here). Before PR #7 this theorem was `Transcendental ℚ Real.pi`, i.e. Lindemann's theorem under another name.
- `GPC_P1_H2` and `GPC_SpecQBar_H0` hold in **non-degenerate** models: the de Rham space is ℂ and the algebraic subspace is the ℚ-span of `1`, a proper subspace (`P1_H2_algebraicCycleSubspace_ne_top`, `SpecQBar_H0_algebraicCycleSubspace_ne_top`). They say a class with rational normalized periods is a rational multiple of the generator; elementary (cancel `(2πi)^k ≠ 0`). Before PR #7 the subspace was `⊤` and they were trivial. `GPC.directSum` is componentwise.
- `GPC_CM_elliptic_curve` is **conditional**: for every `PeriodPair` with algebraic `g₂, g₃` and complex multiplication (`HasComplexMultiplication`, a definition), the actual periods and quasi-periods `periodTuple L = (ω₁, ω₂, η₁, η₂)` satisfy `EllipticPeriodConjecture L 2` (some 2 are algebraically independent over ℚ, no 3 are), **assuming** the named hypotheses `ChudnovskyTheorem` (lower bound) and `CMPeriodUpperBound` (upper bound), taken as explicit arguments. **Neither hypothesis is proved**, so the CM case is **not** proved unconditionally. Proved about these periods: Legendre's relation `periodTuple_legendre` (via `quasiPeriod₁_eq_eta₁`, `quasiPeriod₂_eq_eta₂` and stage 1). The old ℕ-arithmetic step is kept as `CMEllipticMotiveData.trdeg_eq_galoisDim`; it is not a statement about elliptic curves.
- Chudnovsky's theorem is stated faithfully as `ChudnovskyTheorem` (lattices with algebraic `g₂, g₃`) and is **not proved**; its only use is as an explicit hypothesis of `GPC_CM_elliptic_curve`. `ChudnovskyBound E` remains an explicit hypothesis.
- The kernel certificate's "143 theorems in 9 modules" (at merge be33fb3, run 48360777246) counts *audited declarations*: **103** are hand-written `theorem`s (58) or `lemma`s (45), 6 are proof-valued structure fields, and 34 are declarations Lean generates. The earlier run 48350877984 at cb91f28 reported 123; the extra 20 are 12 theorems added to `Semantics.lean` by PR #8 plus 8 equation lemmas Lean generated there.
- **Legendre sign convention.** `EllipticPeriodQuadruple` records `ω₁ η₂ − ω₂ η₁ = 2πi`. This is the **opposite** sign of the classical `η₁ ω₂ − η₂ ω₁ = 2πi` for `Im(ω₂/ω₁) > 0` used by Waldschmidt; the two agree after exchanging the indices 1 ↔ 2.

Every numbered theorem, corollary, proposition or lemma of the paper `paper/gpc-lean-note.tex` whose header names a Lean declaration (11 of them) is pinned by the **Truth Gate**; named hypotheses, definitions and remarks are not locked (see below and [TRUTH_GATE.md](TRUTH_GATE.md)).

## Zenodo

- *Lean 4 Formalization of Grothendieck Period Conjectures (Full Source Package)*, current version v2.0.2 (2026-12-10): [10.5281/zenodo.25069767](https://doi.org/10.5281/zenodo.25069767)
- *Machine-Checkable Boundary Markers and Lean Formalizations of Period Conjectures*: [10.5281/zenodo.24575815](https://doi.org/10.5281/zenodo.24575815) (shared with [four-frontiers-boundary-markers](https://github.com/BenFrohman/four-frontiers-boundary-markers))

## Module Overview

Only the modules below exist. Modules named `TensorProduct`, `PeriodTorsor` and `Tannakian` appeared in an earlier commit message but were **never committed**; they are not part of this repository.

| Module | Description | Proof Status |
| :--- | :--- | :--- |
| `GrothendieckPeriod/GPC.lean` | Bost–Charles cohomological model `VarietyCohomology k`, `HasRationalPeriods`, `GPC`, `cycle_iff_rational_periods`; `lindemannPiTranscendental`; `tatePeriod`, `tatePeriod_eq`, `TateMotivePeriodConjecture`, `grothendieck_period_projective_line`. | **No sorry.** `grothendieck_period_projective_line : TateMotivePeriodConjecture` (∮ dz/z = 2πi is transcendental) is proved from `transcendental_pi`; the identification of the motive ℚ(−1) with this period is not formalized |
| `GrothendieckPeriod/PiTranscendental.lean` | Full proof of Lindemann's theorem `transcendental_pi : Transcendental ℚ Real.pi` (Galois-theoretic algebraic part + Mathlib's analytic part of Lindemann–Weierstrass). | **Proved, no hypothesis** |
| `GrothendieckPeriod/TateMotive.lean` | Model `P1_H2 : VarietyCohomology 1` of $H^2(\mathbb{P}^1)$ (de Rham ℂ, algebraic subspace the ℚ-span of the hyperplane class, proved ≠ `⊤`), `GPC_P1_H2`, pullback functoriality `HasRationalPeriods.pullback`. | **No sorry.** `GPC_P1_H2` is elementary but non-degenerate |
| `GrothendieckPeriod/DirectSum.lean` | Model `SpecQBar_H0 : VarietyCohomology 0` (de Rham ℂ, algebraic subspace the ℚ-span of the fundamental class, proved ≠ `⊤`), `GPC_SpecQBar_H0`, direct sums `X.directSum Y`, `GPC.directSum`. | **No sorry.** `GPC_SpecQBar_H0` is elementary but non-degenerate; `GPC.directSum` is componentwise |
| `GrothendieckPeriod/ClassicalBounds.lean` | Elliptic period quadruples, `ChudnovskyBound E`, the faithful `ChudnovskyTheorem` statement, `MotivicPeriodData`, `CMEllipticMotiveData` (ℕ step `CMEllipticMotiveData.trdeg_eq_galoisDim`), `periodTuple`, `quasiPeriod₁_eq_eta₁`, `periodTuple_legendre`, `HasComplexMultiplication`, `CMPeriodUpperBound`, `EllipticPeriodConjecture`, `GPC_CM_elliptic_curve`. | **No sorry.** `ChudnovskyTheorem` and `CMPeriodUpperBound` are named hypotheses, **not proved**. `GPC_CM_elliptic_curve` is **conditional** on both (explicit arguments) and is about the actual periods of a lattice |
| `GrothendieckPeriod/Semantics.lean` | Truth Gate: an independent transcription `paper_claim_<id>` of each Lean-named theorem of the paper, `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>` (never `Iff.rfl`), and `<name>_locked`. | **No sorry** |
| `GrothendieckPeriod/EllipticZeta.lean` | Weierstrass ζ of a period lattice (Mathlib's `PeriodPair`): the Mittag-Leffler series converges locally uniformly, ζ is holomorphic off the lattice, ζ is odd. | **No sorry.** Stage 1 of the path toward `ChudnovskyTheorem`; does not prove it |
| `GrothendieckPeriod/EllipticQuasiPeriod.lean` | ζ′ = −℘, quasi-periods `η₁ = 2ζ(ω₁/2)`, `η₂ = 2ζ(ω₂/2)` and ζ(z + ωᵢ) = ζ(z) + ηᵢ. | **No sorry.** Stage 1; does not prove `ChudnovskyTheorem` |
| `GrothendieckPeriod/EllipticLegendre.lean` | Legendre's relation `η₁ω₂ − η₂ω₁ = 2πi` for `Im(ω₂/ω₁) > 0` (classical sign, opposite to `EllipticPeriodQuadruple`), via Cauchy's theorem on a rectangle and the cotangent Mittag-Leffler series. | **No sorry.** Stage 1; does not prove `ChudnovskyTheorem` |
| `GrothendieckPeriod/AxiomCheck.lean` | `#print axioms` audit target. | No `sorry` in this file |

## How to reproduce

One command, from a clone (needs [elan](https://github.com/leanprover/elan); it installs `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
lake exe cache get && lake build
```

The dependency lock file is `lake-manifest.json`. It was produced by Lake itself in the **Lake manifest** CI workflow, not written by hand.

## What CI checks

- **Kernel certificate** (`.github/workflows/kernel-certificate.yml`): installs the pinned toolchain with elan, records the toolchain and the sha256 of `lake-manifest.json`, runs `lake build`, scans every tracked `.lean` file and the full build log for `sorry`/`admit`/`native_decide`/`axiom` (no skip lists), runs `#print axioms` (`collectAxioms`) on every theorem, and replays every module through Lean's external kernel checker. The raw logs are uploaded as the `kernel-certificate` artifact of each run. Only that official CI artifact counts as a certificate.
- **Lean header** (`.github/workflows/lean-header.yml`): every Lean file starts with the copyright block (`scripts/lean_header.py --check .`).
- **Lake manifest** (`.github/workflows/lake-manifest.yml`): regenerates the lock file with `lake update` when the lakefile or toolchain changes.

- **Truth Gate** (`.github/workflows/truth-gate.yml`, `scripts/verify-lock.sh`): checks `GrothendieckPeriod/Semantics.lean` against `truth-gate.lock.json`, which pins the sha256 of every locked statement and of the paper `paper/gpc-lean-note.tex`; checks that every quoted sentence occurs in the paper, that every Lean-named theorem or corollary of the paper has a lock entry, that the paper is byte-identical to the output of `paper/source/build_tex.py` on `paper/source/template.tex`, then builds and audits axioms. See [TRUTH_GATE.md](TRUTH_GATE.md).

Accepted axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## The paper

`paper/gpc-lean-note.tex` (CC BY 4.0) is **generated**: edit `paper/source/template.tex` and run `python3 paper/source/build_tex.py` from the repository root; never edit the `.tex` by hand. The Lean blocks are verbatim excerpts of the source. After an approved change, regenerate the lock with `python3 scripts/make-lock.py`.

## License and citation

Lean code: Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Papers: CC BY 4.0.

Copyright (c) 2026 Benjamin Stanley Frohman ([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.

## Zenodo records: current versions

Zenodo records cited above or linking to this repository, with their concept DOI and the current version on Zenodo. Version DOIs cited elsewhere in this README for a specific earlier version are left as they were.

- Lindemann's Theorem and Classical Special Cases of the Grothendieck Period Conjecture in Lean 4: ℙ¹, the Tate Motive ℚ(−1), and a Conditional CM Elliptic Curve Theorem: concept DOI (all versions) [10.5281/zenodo.25019258](https://doi.org/10.5281/zenodo.25019258); current version: [10.5281/zenodo.25062742](https://doi.org/10.5281/zenodo.25062742) (reserved on the unpublished v1.0.2 draft; previous version v1.0.1, published 2026-12-10: [10.5281/zenodo.25062313](https://doi.org/10.5281/zenodo.25062313)).
- Lean 4 Formalization of Grothendieck Period Conjectures (Full Source Package): concept DOI (all versions) [10.5281/zenodo.24575821](https://doi.org/10.5281/zenodo.24575821); current version v2.0.2 (2026-12-10) [10.5281/zenodo.25069767](https://doi.org/10.5281/zenodo.25069767).

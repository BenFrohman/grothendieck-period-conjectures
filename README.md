# Grothendieck Period Conjectures in Lean 4

[![Kernel certificate](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/lean-header.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24575822.svg)](https://doi.org/10.5281/zenodo.24575822) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

Formalization in **Lean 4** (v4.36.0) and **Mathlib** of a cohomological model of **Bost–Charles's $\mathrm{GPC}^k(X)$**, a complete proof of **Lindemann's theorem**, and a *conditional* arithmetic deduction for CM elliptic curves. The **Grothendieck period conjecture is not proved here**, in general or for any motive beyond what is listed below.

**Status.** There is no `sorry` and no custom axiom; every audited declaration uses at most `propext`, `Classical.choice`, `Quot.sound`.

- **Proved outright:** Lindemann's theorem `transcendental_pi : Transcendental ℚ Real.pi` (`GrothendieckPeriod/PiTranscendental.lean`, no hypotheses).
- `grothendieck_period_projective_line` is proved, but its Lean statement is **literally `Transcendental ℚ Real.pi`**. Its identification with the period conjecture for the Tate motive ℚ(−1) is classical and is **not formalized** (Lean has no motive ℚ(−1) and no motivic Galois group here).
- `GPC_P1_H2` and `GPC_SpecQBar_H0` are **trivial**: the models take the algebraic subspace to be `⊤`. `GPC.directSum` is componentwise.
- `GPC_CM_elliptic_curve` is **conditional**: it is arithmetic in ℕ (from `a ≤ b`, `b = 2`, `2 ≤ a` conclude `a = b`) applied to three *input* fields of `CMEllipticMotiveData` (André's torsor bound, `dim G_mot = 2`, Chudnovsky's lower bound). `trdegOverQ` and `galoisDim` are plain natural numbers; **nothing in Lean ties them to periods**.
- Chudnovsky's theorem is stated faithfully as `ChudnovskyTheorem` (lattices with algebraic `g₂, g₃`) and is **not proved**; no theorem assumes it. `ChudnovskyBound E` remains an explicit hypothesis.
- The kernel certificate's "37 theorems" counts *audited declarations*; only **14** of them are hand-written `theorem`s (the others are declarations Lean generates).
- **Legendre sign convention.** `EllipticPeriodQuadruple` records `ω₁ η₂ − ω₂ η₁ = 2πi`. This is the **opposite** sign of the classical `η₁ ω₂ − η₂ ω₁ = 2πi` for `Im(ω₂/ω₁) > 0` used by Waldschmidt; the two agree after exchanging the indices 1 ↔ 2.

Every statement that the paper `paper/gpc-lean-note.tex` makes about a Lean theorem is pinned by the **Truth Gate** (see below and [TRUTH_GATE.md](TRUTH_GATE.md)).

## Zenodo

- *Lean 4 Formalization of Grothendieck Period Conjectures (Full Source Package)*: [10.5281/zenodo.24575822](https://doi.org/10.5281/zenodo.24575822)
- *Machine-Checkable Boundary Markers and Lean Formalizations of Period Conjectures*: [10.5281/zenodo.24575815](https://doi.org/10.5281/zenodo.24575815) (shared with [four-frontiers-boundary-markers](https://github.com/BenFrohman/four-frontiers-boundary-markers))

## Module Overview

Only the modules below exist. Modules named `TensorProduct`, `PeriodTorsor` and `Tannakian` appeared in an earlier commit message but were **never committed**; they are not part of this repository.

| Module | Description | Proof Status |
| :--- | :--- | :--- |
| `GrothendieckPeriod/GPC.lean` | Bost–Charles cohomological model `VarietyCohomology k`, `HasRationalPeriods`, `GPC`, `cycle_iff_rational_periods`; `lindemannPiTranscendental`; `grothendieck_period_projective_line`. | **No sorry.** `grothendieck_period_projective_line : Transcendental ℚ Real.pi` is proved; the link to ℚ(−1) is not formalized |
| `GrothendieckPeriod/PiTranscendental.lean` | Full proof of Lindemann's theorem `transcendental_pi : Transcendental ℚ Real.pi` (Galois-theoretic algebraic part + Mathlib's analytic part of Lindemann–Weierstrass). | **Proved, no hypothesis** |
| `GrothendieckPeriod/TateMotive.lean` | Model `P1_H2 : VarietyCohomology 1` of $H^2(\mathbb{P}^1)$ with algebraic subspace `⊤`, `GPC_P1_H2`, pullback functoriality `HasRationalPeriods.pullback`. | **No sorry.** `GPC_P1_H2` is trivial (subspace `⊤`) |
| `GrothendieckPeriod/DirectSum.lean` | Model `SpecQBar_H0 : VarietyCohomology 0` with algebraic subspace `⊤`, `GPC_SpecQBar_H0`, direct sums `X.directSum Y`, `GPC.directSum`. | **No sorry.** `GPC_SpecQBar_H0` is trivial (subspace `⊤`); `GPC.directSum` is componentwise |
| `GrothendieckPeriod/ClassicalBounds.lean` | Elliptic period quadruples, `ChudnovskyBound E`, the faithful `ChudnovskyTheorem` statement, `MotivicPeriodData`, `CMEllipticMotiveData`, `GPC_CM_elliptic_curve`. | **No sorry.** `ChudnovskyTheorem` is stated, **not proved**. `GPC_CM_elliptic_curve` is **conditional** on the structure fields `trdeg_le_galoisDim`, `cm_galois_dim`, `chudnovsky_lower_bound` and is ℕ arithmetic |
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

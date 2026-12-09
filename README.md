# Grothendieck Period Conjectures in Lean 4

[![Kernel certificate](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/grothendieck-period-conjectures/actions/workflows/lean-header.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24575822.svg)](https://doi.org/10.5281/zenodo.24575822) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

Formalization in **Lean 4** (v4.36.0) and **Mathlib** of the cohomological, linear-algebraic, and Tannakian structures surrounding the **Grothendieck Period Conjectures**, **Bost–Charles's $\mathrm{GPC}^k(X)$**, and **André's Generalized Period Conjecture**.

**Status:** the conjectures themselves are not proved here. The repository states them and proves structural facts around them. There is no `sorry` and no custom axiom. **Lindemann's theorem (π is transcendental over ℚ) is proved in full** in `GrothendieckPeriod/PiTranscendental.lean`, so `grothendieck_period_projective_line` is unconditional. Chudnovsky's theorem is stated faithfully (`ChudnovskyTheorem`) but not proved; `GPC_CM_elliptic_curve` remains conditional on the fields of `CMEllipticMotiveData`.

## Zenodo

- *Lean 4 Formalization of Grothendieck Period Conjectures (Full Source Package)*: [10.5281/zenodo.24575822](https://doi.org/10.5281/zenodo.24575822)
- *Machine-Checkable Boundary Markers and Lean Formalizations of Period Conjectures*: [10.5281/zenodo.24575815](https://doi.org/10.5281/zenodo.24575815) (shared with [four-frontiers-boundary-markers](https://github.com/BenFrohman/four-frontiers-boundary-markers))

## Module Overview

| Module | Description | Proof Status |
| :--- | :--- | :--- |
| `GrothendieckPeriod/GPC.lean` | Bost–Charles cohomological model `VarietyCohomology k`, `HasRationalPeriods`, `GPC`, and `cycle_iff_rational_periods`. | **Closed (no sorry)**; `grothendieck_period_projective_line` is unconditional |
| `GrothendieckPeriod/PiTranscendental.lean` | Full proof of Lindemann's theorem `transcendental_pi : Transcendental ℚ Real.pi` (Galois-theoretic algebraic part + Mathlib's analytic part of Lindemann–Weierstrass). | **Closed (no sorry, no hypothesis)** |
| `GrothendieckPeriod/TateMotive.lean` | Explicit realization `P1_H2 : VarietyCohomology 1` for $H^2(\mathbb{P}^1)$, unconditional proof `GPC_P1_H2`, and pullback functoriality `HasRationalPeriods.pullback`. | **Closed (no sorry)** |
| `GrothendieckPeriod/DirectSum.lean` | Point realization `SpecQBar_H0 : VarietyCohomology 0`, unconditional proof `GPC_SpecQBar_H0`, direct sums `X.directSum Y`, and `GPC.directSum`. | **Closed (no sorry)** |
| `GrothendieckPeriod/TensorProduct.lean` | Künneth tensor product `X.tensor Y : VarietyCohomology (k₁ + k₂)` and preservation of period rationality on pure tensors `HasRationalPeriods.tmul`. | **Closed (no sorry)** |
| `GrothendieckPeriod/PeriodTorsor.lean` | Rank-$n$ de Rham–Betti `ComparisonSystem n`, the period subalgebra $\mathbb{Q}[P_{ij}] \subseteq \mathbb{C}$, and unconditional proof `periodSubalgebra_changeOfBasis_eq` of invariance under $\mathrm{GL}_n(\mathbb{Q}) \times \mathrm{GL}_n(\mathbb{Q})$. | **Closed (no sorry)** |
| `GrothendieckPeriod/Tannakian.lean` | Nori-motive formulation `GrothendieckPeriodConjecture`, André's generalization `AndrePeriodConjecture`, and unconditional equivalence `Grothendieck_iff_Andre_over_Q` over $\mathbb{Q}$. | **Closed (no sorry)** |
| `GrothendieckPeriod/ClassicalBounds.lean` | Elliptic period quadruples, formal statement of Chudnovsky's bound, and unconditional deduction `GPC_CM_elliptic_curve` for CM elliptic curves. | **No sorry.** `ChudnovskyBound E` is an explicit hypothesis on one quadruple; the faithful `ChudnovskyTheorem` (lattices with algebraic g₂, g₃) is stated, **not proved**. `GPC_CM_elliptic_curve` is conditional on the structure fields `trdeg_le_galoisDim` and `chudnovsky_lower_bound` |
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

Accepted axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## License and citation

Lean code: Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Papers: CC BY 4.0.

Copyright (c) 2026 Benjamin Stanley Frohman ([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.

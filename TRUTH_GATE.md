# TRUTH GATE: read this first

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718). This file is the root instruction for every
person and every automated agent that touches this repository. **Nothing from this repository is published,
released, deposited on Zenodo, cited or claimed unless the `Truth Gate` check is green on the exact commit
being cited.**

## The vacuity trap

A paper states its claim in mathematical English. Lean can check `formal_claim ↔ paper_claim` only once
`paper_claim` is itself written in Lean. If `paper_claim` were defined to be `formal_claim`, or unfolded to
it, or aliased it, `intended_correspondence` would be `Iff.rfl`: it would prove nothing, and the gate would
pass anything. That is forbidden.

## The lock

`GrothendieckPeriod/Semantics.lean` holds, **for every numbered theorem, corollary, proposition or lemma of
`paper/gpc-lean-note.tex` whose header names a Lean declaration** (11 entries):

| id | Lean theorem | what the paper says it is |
| :--- | :--- | :--- |
| `lindemann` | `GrothendieckPeriod.PiTranscendence.transcendental_pi` | π is transcendental over ℚ; proved outright |
| `p1` | `GrothendieckPeriod.grothendieck_period_projective_line` | the period `∮ dz/z` (= 2πi) of ℚ(−1) is transcendental over ℚ, proved from `lindemann`; the identification of the motive with this period is classical and **not formalized** |
| `gpcp1` | `GrothendieckPeriod.GPC_P1_H2` | non-degenerate model (de Rham ℂ, algebraic subspace ℚ·1 ≠ `⊤`); elementary |
| `gpcpt` | `GrothendieckPeriod.GPC_SpecQBar_H0` | non-degenerate model (de Rham ℂ, algebraic subspace ℚ·1 ≠ `⊤`); elementary |
| `dsum` | `GrothendieckPeriod.GPC.directSum` | componentwise |
| `cm` | `GrothendieckPeriod.GPC_CM_elliptic_curve` | **conditional** on the named hypotheses Chudnovsky's theorem and the CM upper bound (not proved); about the actual periods of a lattice |
| `tateperiod` | `GrothendieckPeriod.tatePeriod_eq` | `∮_{|z|=1} dz/z = 2πi` (Cauchy's integral; not a statement about motives) |
| `legendre` | `GrothendieckPeriod.periodTuple_legendre` | Legendre's relation `η₁ω₂ − η₂ω₁ = 2πi` for the actual quasi-periods, `Im(ω₂/ω₁) > 0`; classical, not used by the CM theorem |
| `natstep` | `GrothendieckPeriod.CMEllipticMotiveData.trdeg_eq_galoisDim` | arithmetic in ℕ only; not about elliptic curves |
| `p1top` | `GrothendieckPeriod.P1_H2_algebraicCycleSubspace_ne_top` | the ℚ-span of `1` in ℂ is not `⊤` (non-degenerate `H²(ℙ¹)` model) |
| `pttop` | `GrothendieckPeriod.SpecQBar_H0_algebraicCycleSubspace_ne_top` | the same for the `H⁰(Spec ℚ̄)` model |

Each entry consists of

* `paper_claim_<id>`: an independent transcription of what the paper says. Its doc comment carries the
  quote(s) verbatim from the paper, the paper path and its sha256. It is written in Mathlib vocabulary only
  (polynomials over ℚ, finite sums, ℚ-modules, linear maps, ℕ) inside the `PAPER TRANSCRIPTION` region, and
  never mentions a constant of the development (`VarietyCohomology`, `GPC`, `P1_H2`, `Transcendental`,
  `MotivicPeriodData`, `trdegOverQ`, …) or `formal_claim`;
* `formal_claim_<id>`: the statement of the Lean theorem;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions by real
  reasoning (polynomial ↔ coefficient sums, structure ↔ raw data; never `Iff.rfl`, `rfl` or `id`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`
  of the Lean theorem.

Conditional statements keep every hypothesis explicit on both sides: `paper_claim_cm` has the
premises algebraic `g₂`, algebraic `g₃`, complex multiplication, (H1) Chudnovsky's theorem and (H2) the
CM upper bound, each written out in Mathlib vocabulary, exactly as in the paper.

`truth-gate.lock.json` records the paper sha256, the template sha256, the sha256 of every statement and proof
block, the transcription region and the quotes, and the paper's facts that are not theorems (143 audited
declarations at merge `be33fb3`, run 48360777246, of which 103 are hand-written `theorem`s or `lemma`s; the package's Legendre sign `ω₁η₂ − ω₂η₁ = 2πi` is the
opposite of the classical `η₁ω₂ − η₂ω₁ = 2πi`, `Im(ω₂/ω₁) > 0`, used by Waldschmidt). Changing a locked
statement needs the author's explicit approval and a new lock. Never edit `Semantics.lean` or the lock to make
the gate pass: a mismatch stays red and is reported.

## The paper is generated

`paper/gpc-lean-note.tex` is the output of `python3 paper/source/build_tex.py` on
`paper/source/template.tex` and the Lean source. **Never edit the `.tex` by hand**: edit the template, rebuild,
and regenerate the lock (`python3 scripts/make-lock.py`) in the same pull request. The gate rebuilds the paper
and rejects any byte difference.

## What `scripts/verify-lock.sh` rejects

* a missing lock or semantics file; a `paper_claim` that mentions the development's constants or
  `formal_claim`, or whose text equals the formal statement's text;
* a correspondence proved by `rfl`/`Iff.rfl`/`Iff.refl`/`id`, or not proved in both directions; a public
  theorem not obtained via `.mp` of the Lean theorem; a Lean theorem that is not in the source;
* a quote that is not verbatim in the paper and in `Semantics.lean`; a paper, template or hash mismatch; a
  paper that is not byte-identical to the generated one;
* a Lean-named theorem/corollary/proposition/lemma of the paper with no lock entry, or a lock entry that the
  paper does not state;
* `sorry`, `admit`, `native_decide` or a custom `axiom` in any tracked `.lean` file; a failed `lake build`;
* any locked theorem or correspondence whose `#print axioms` is not a subset of `propext`,
  `Classical.choice`, `Quot.sound`, or that has `sorryAx`.

There are no skip lists and no swallowed failures (`scripts/check_no_skips.py` guards this).

## Approval status

Every `paper_claim` transcription is **APPROVED** by Benjamin Stanley Frohman, who signed off in chat on
2026-12-09 at 21:20 CT with the words "approve both" (`truth-gate.lock.json`, field `approval`; scope: all 11
lock entries). The kernel certifies only that the Lean development proves the
locked, independently transcribed statements; it cannot check that a transcription says what the author meant.
A change to a locked statement needs the author's explicit approval again and a new lock.

## Rule for new theorems

A theorem added to the package and stated in the paper with its Lean name gets its lock entry in the same pull
request (the gate fails otherwise).

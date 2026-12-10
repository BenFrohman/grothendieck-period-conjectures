#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
"""Regenerate truth-gate.lock.json from GrothendieckPeriod/Semantics.lean and the paper.

Run only when the author has approved a change to a locked statement (TRUTH_GATE.md). Never run it
to make a red gate green: a hash mismatch means a statement or the paper changed.
"""
import hashlib, json, re, subprocess, sys

SEM_PATH = "GrothendieckPeriod/Semantics.lean"
PAPER = "paper/gpc-lean-note.tex"
TEMPLATE = "paper/source/template.tex"
# id, Lean theorem (fully qualified), public locked theorem, paper label
ENTRIES = [
    ("lindemann", "GrothendieckPeriod.PiTranscendence.transcendental_pi", "transcendental_pi_locked", "thm:lindemann"),
    ("p1", "GrothendieckPeriod.grothendieck_period_projective_line", "grothendieck_period_projective_line_locked", "cor:p1"),
    ("gpcp1", "GrothendieckPeriod.GPC_P1_H2", "GPC_P1_H2_locked", "thm:gpcp1"),
    ("gpcpt", "GrothendieckPeriod.GPC_SpecQBar_H0", "GPC_SpecQBar_H0_locked", "thm:gpcpt"),
    ("dsum", "GrothendieckPeriod.GPC.directSum", "directSum_locked", "thm:directsum"),
    ("cm", "GrothendieckPeriod.GPC_CM_elliptic_curve", "GPC_CM_elliptic_curve_locked", "thm:cm"),
    ("tateperiod", "GrothendieckPeriod.tatePeriod_eq", "tatePeriod_eq_locked", "prop:tateperiod"),
    ("legendre", "GrothendieckPeriod.periodTuple_legendre", "periodTuple_legendre_locked", "prop:legendre"),
    ("natstep", "GrothendieckPeriod.CMEllipticMotiveData.trdeg_eq_galoisDim", "trdeg_eq_galoisDim_locked", "prop:natstep"),
    ("p1top", "GrothendieckPeriod.P1_H2_algebraicCycleSubspace_ne_top", "P1_H2_algebraicCycleSubspace_ne_top_locked", "prop:p1top"),
    ("pttop", "GrothendieckPeriod.SpecQBar_H0_algebraicCycleSubspace_ne_top", "SpecQBar_H0_algebraicCycleSubspace_ne_top_locked", "prop:pttop"),
]
NOTES = {
    "lindemann": "Proved outright, no hypotheses.",
    "p1": "TateMotivePeriodConjecture: the period ∮_{|z|=1} dz/z (= 2πi, tatePeriod_eq) of the Tate motive "
          "ℚ(−1) is algebraically independent over ℚ; proved from transcendental_pi. The identification of "
          "ℚ(−1) with this period and with 𝔾_m is classical and NOT formalized (it is the definition).",
    "gpcp1": "Non-degenerate model (de Rham ℂ, algebraic subspace = ℚ-span of 1, proved ≠ ⊤): a class with "
             "periods in ℚ·2πi is a rational multiple of 1. Elementary.",
    "gpcpt": "Non-degenerate model (de Rham ℂ, algebraic subspace = ℚ-span of 1, proved ≠ ⊤): a class with "
             "rational periods is a rational multiple of 1. Elementary.",
    "dsum": "Componentwise.",
    "tateperiod": "The complex integral of z⁻¹ over the unit circle is 2πi (Mathlib's Cauchy integral). A "
                  "computation, not a statement about motives.",
    "legendre": "Legendre's relation η₁ω₂ − η₂ω₁ = 2πi for the actual quasi-periods of a lattice with "
                "Im(ω₂/ω₁) > 0. Classical; proved in stage 1 and transferred. Not used by GPC_CM_elliptic_curve.",
    "natstep": "Arithmetic in ℕ only (a ≤ b, b = 2, 2 ≤ a give a = b); not a statement about elliptic curves.",
    "p1top": "Non-degeneracy of the H²(ℙ¹) model: the ℚ-span of 1 in ℂ is not ⊤.",
    "pttop": "Non-degeneracy of the H⁰(Spec ℚ̄) model: the ℚ-span of 1 in ℂ is not ⊤.",
    "cm": "CONDITIONAL on two named hypotheses (explicit premises on both sides): ChudnovskyTheorem (lower "
          "bound) and CMPeriodUpperBound (upper bound), neither proved. Conclusion: for every PeriodPair with "
          "algebraic g₂, g₃ and CM, trdeg_ℚ ℚ(ω₁, ω₂, η₁, η₂) = 2 for the actual (quasi-)periods.",
}
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


def quotes(i):
    m = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    return re.findall(r'@quote: "(.*)"', m.group(1))


region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
try:
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip()
except Exception:
    commit = "unknown"
lock = {
    "schema": 2,
    "repo": "BenFrohman/grothendieck-period-conjectures",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "generatedAtCommit": commit,
    "approval": {
        "status": "APPROVED",
        "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
        "approvedBy": "Benjamin Stanley Frohman",
        "approvedAt": "2026-12-09 21:20 CT",
        "quote": "approve both",
        "scope": "All 11 lock entries (lindemann, p1, gpcp1, gpcpt, dsum, cm, tateperiod, legendre, natstep, p1top, pttop): the paper_claim transcriptions in GrothendieckPeriod/Semantics.lean",
        "note": "Approved by Benjamin Stanley Frohman in chat on 2026-12-09 at 21:20 CT (\"approve both\"). "
                "The approval covers the transcriptions only: the kernel certifies that the Lean development inhabits the "
                "locked, independently transcribed statements; it cannot check that a transcription says what the author meant. "
                "No statement, quote, paper_claim or hash changed when this approval was recorded.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read()),
              "generatedFrom": TEMPLATE, "templateSha256": sha(open(TEMPLATE, "rb").read()),
              "generator": "paper/source/build_tex.py"},
    "paperFacts": {
        "auditedDeclarations": 143,
        "handWrittenTheorems": 103,
        "note": "The paper's 143 counts declarations audited by the kernel-certificate run 48360777246 at "
                "merge be33fb3 in 9 modules (103 written `theorem` (58) or `lemma` (45) in the source, 6 "
                "proof-valued structure fields, 34 generated by Lean). Run 48350877984 at cb91f28 reported 123; "
                "the extra 20 are 12 theorems added to Semantics.lean by PR #8 and 8 equation lemmas generated there. The Legendre relation in the package, ω₁η₂ − ω₂η₁ = 2πi, is the "
                "opposite sign of the classical η₁ω₂ − η₂ω₁ = 2πi (Im(ω₂/ω₁) > 0) used by Waldschmidt.",
    },
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for i, full, pub, label in ENTRIES:
    lock["entries"].append({
        "id": i, "leanTheorem": full, "publicTheorem": "GrothendieckPeriod.Semantics." + pub,
        "paperLabel": label, "status": NOTES[i], "quotes": quotes(i),
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", pub).encode()),
    })
with open("truth-gate.lock.json", "w", encoding="utf-8") as f:
    json.dump(lock, f, indent=2, ensure_ascii=False)
    f.write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))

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
        "status": "PENDING AUTHOR APPROVAL",
        "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
        "note": "Every paper_claim transcription awaits the author's sign-off (TRUTH_GATE.md). The kernel "
                "certifies only that the Lean development inhabits the locked, independently transcribed statements.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read()),
              "generatedFrom": TEMPLATE, "templateSha256": sha(open(TEMPLATE, "rb").read()),
              "generator": "paper/source/build_tex.py"},
    "paperFacts": {
        "auditedDeclarations": 37,
        "handWrittenTheorems": 14,
        "note": "The paper's 37 counts declarations audited by the kernel-certificate run 48276236809 at "
                "merge 4cb10f2 (theorems written in the source plus declarations Lean generates); only 14 are "
                "hand-written `theorem`s. The Legendre relation in the package, ω₁η₂ − ω₂η₁ = 2πi, is the "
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

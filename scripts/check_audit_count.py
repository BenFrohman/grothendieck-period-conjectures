#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Checks that every audited-declaration count quoted in the paper and the docs equals the count of
the kernel-certificate audit of THIS commit (cert-out/axioms.raw.txt, written by the Kernel
certificate workflow just before this script runs).

Quoted counts are read from:
  * paper/gpc-lean-note.tex : the line "AUDIT PASS: N theorems in M modules ..."
  * paper/gpc-lean-note.tex : "N audited declarations in M modules"
  * README.md               : the kernel certificate's "N theorems in M modules"
  * truth-gate.lock.json    : paperFacts.auditedDeclarations
The paper is generated from paper/source/template.tex, so the generated file is what is checked;
the script also checks that the committed .tex is byte-identical to the generated one.
Any missing quote, or any N or M that differs from the audit, fails. There is no skip list."""
import hashlib, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
AX = sys.argv[1] if len(sys.argv) > 1 else "cert-out/axioms.raw.txt"
fail = []

audit = open(AX, encoding="utf-8").read().splitlines()
decls = [l for l in audit if l.startswith("'")]
modules = {m.group(1) for l in decls for m in [re.search(r"\[module ([^\]]+)\]", l)] if m}
n_audit, m_audit = len(decls), len(modules)
print(f"audit: {n_audit} audited declarations in {m_audit} modules ({AX})")

subprocess.run([sys.executable, "paper/source/build_tex.py", ".", "/tmp/gpc_audit_rebuild.tex"], check=True,
               stdout=subprocess.DEVNULL)
if open("/tmp/gpc_audit_rebuild.tex", "rb").read() != open("paper/gpc-lean-note.tex", "rb").read():
    fail.append("paper/gpc-lean-note.tex is not byte-identical to the file generated from the template")

quotes = [
    ("paper/gpc-lean-note.tex", r"AUDIT PASS: (\d+) theorems in (\d+) modules"),
    ("paper/gpc-lean-note.tex", r"(\d+) audited declarations in (\d+) modules"),
    ("README.md", r"kernel certificate's \"(\d+) theorems in (\d+) modules\""),
]
for path, pat in quotes:
    text = open(path, encoding="utf-8").read()
    hits = re.findall(pat, text)
    if not hits:
        fail.append(f"{path}: no quoted count matching /{pat}/")
        continue
    for n, m in hits:
        ok = int(n) == n_audit and int(m) == m_audit
        print(f"{path}: quoted {n} declarations, {m} modules -> {'OK' if ok else 'MISMATCH'}")
        if not ok:
            fail.append(f"{path}: quoted {n}/{m}, audit has {n_audit}/{m_audit}")

lock = json.load(open("truth-gate.lock.json", encoding="utf-8"))
ln = lock["paperFacts"]["auditedDeclarations"]
print(f"truth-gate.lock.json paperFacts.auditedDeclarations: {ln} -> {'OK' if ln == n_audit else 'MISMATCH'}")
if ln != n_audit:
    fail.append(f"lock paperFacts.auditedDeclarations {ln} != audit {n_audit}")

if fail:
    for f in fail:
        print("AUDIT COUNT CHECK: FAIL " + f)
    sys.exit(1)
print("AUDIT COUNT CHECK: PASS")

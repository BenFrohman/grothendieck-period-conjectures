#!/usr/bin/env python3
"""Tiny Lean-source indexer: fully-qualified declaration names, structure fields, and
statement extraction (verbatim lines).  Used by build_tex.py and check_paper.py."""
import re, pathlib

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(theorem|lemma|def|structure|class|inductive|abbrev|instance)\s+([^\s:({\[]+)')

def index(repo):
    """return dict fullname -> (file, lineno, kind) incl. structure fields as Struct.field"""
    out = {}
    for f in sorted(pathlib.Path(repo).glob('GrothendieckPeriod/*.lean')):
        ns = []
        cur_struct = None
        lines = f.read_text(encoding='utf-8').split('\n')
        in_comment = False
        for i, ln in enumerate(lines, 1):
            s = ln.strip()
            if in_comment:
                if '-/' in s: in_comment = False
                continue
            if s.startswith('/-'):
                if '-/' not in s: in_comment = True
                continue
            m = re.match(r'^namespace\s+(\S+)', ln)
            if m: ns.append(m.group(1)); cur_struct = None; continue
            m = re.match(r'^end\s+(\S+)', ln)
            if m and ns and ns[-1] == m.group(1): ns.pop(); cur_struct = None; continue
            m = DECL.match(ln)
            if m:
                kind, name = m.group(1), m.group(2)
                full = '.'.join(ns + [name])
                out[full] = (f.name, i, kind)
                cur_struct = full if kind == 'structure' else None
                continue
            if cur_struct:
                if ln and not ln.startswith(' '):
                    cur_struct = None
                    continue
                fm = re.match(r'^\s+\[?(\w+(?:₁|₂)?)\]?\s*:', ln)
                fm2 = re.match(r'^\s+([^\s:]+)\s*:', ln)
                fm = fm2
                if fm and not ln.strip().startswith('--'):
                    out[cur_struct + '.' + fm.group(1).strip('[]')] = (f.name, i, 'field')
    return out

def resolve(name, idx):
    """name as written in paper: may be fully qualified or relative to GrothendieckPeriod."""
    cands = [name, 'GrothendieckPeriod.' + name, 'GrothendieckPeriod.PiTranscendence.' + name]
    return next((c for c in cands if c in idx), None)

def statement(repo, full, idx, body=False):
    """verbatim lines of the declaration header (docstrings and proofs dropped)."""
    f, ln, kind = idx[full]
    lines = (pathlib.Path(repo) / 'GrothendieckPeriod' / f).read_text(encoding='utf-8').split('\n')
    out = []
    i = ln - 1
    if kind == 'structure':
        out.append(lines[i]); i += 1
        in_c = False
        while i < len(lines):
            l = lines[i]
            if in_c:
                if '-/' in l: in_c = False
                i += 1; continue
            if l.strip().startswith('/--'):
                if '-/' not in l: in_c = True
                i += 1; continue
            if l.strip() == '' or (l and not l.startswith(' ')): break
            out.append(l); i += 1
        return out
    if body:
        while i < len(lines) and lines[i].strip() != '':
            out.append(lines[i]); i += 1
        return out
    while i < len(lines):
        l = lines[i]
        if ':=' in l:
            head = l.split(':=')[0].rstrip()
            if head.strip(): out.append(head + (' := …' if False else ''))
            break
        out.append(l); i += 1
        if l.strip() == '': break
    return out

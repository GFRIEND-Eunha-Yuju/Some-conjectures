#!/usr/bin/env python3
"""Check archived build and audit records. No Lean invocation or network access."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path

from audit import check_anchors, STANDARD
from build import ROOT, LOCK, digest, read, relative, require
from replay import EVIDENCE, check_transcript, inputs, lines


def records(name):
    return json.loads((EVIDENCE / name).read_text())


def check_objects(project, extension):
    objects = records('objects.json')
    tickets = records('extension.json')
    selected = set(extension[2:])
    require(objects.keys() == project.keys() and tickets.keys() == selected, 'Object coverage')
    imports = read('imports.json')
    closure = {}
    for m in extension[2:]:
        parents = set(imports[m]) & selected
        require(parents <= closure.keys(), f'Unbuilt dependency: {m}')
        deps = parents.union(*(closure[k] for k in parents))
        closure[m] = deps
        t = tickets[m]
        require(t['source'] == project[m] and t['obj'] == objects[m], f'Wrong build record: {m}')
        encoded = ''.join(f'{k}\t{objects[k]}\n' for k in sorted(deps)).encode()
        require(t['closure'] == len(deps) and t['closure_sha256'] == sha256(encoded).hexdigest(),
                f'Wrong transitive input set: {m}')
    r = records('recompiled.json')
    require(r['anchors'] == 24 and r['modules'] == r['identical'] == len(r['records']) == 15,
            'Bad recompilation counts')
    require({x['module'] for x in r['records']} == {v[0] for v in records('anchors.json').values()},
            'Wrong set of anchor modules')
    for x in r['records']:
        m = x['module']
        require(x['source_sha256'] == project[m] and x['object_sha256'] == x['rebuilt_sha256'] == objects[m]
                and x['warnings'] == x['errors'] == x['exit'] == 0, f'Recompilation mismatch: {m}')


def main():
    base, ext = inputs()
    project = read('project.json')
    check_objects(project, ext)
    summary = records('summary.json')
    require(summary['status'] == 'pass', 'Acceptance failed')
    mapping = {'Joint60.lean': ROOT / 'scripts/Joint60.lean', 'modules.txt': LOCK / 'base.txt',
               'extension.txt': LOCK / 'extension.txt', 'anchors.txt': LOCK / 'anchors.txt',
               'audit01/stats.json': EVIDENCE / 'stats.json', 'replay.log': EVIDENCE / 'replay.log',
               'imports.tsv': EVIDENCE / 'imports.tsv'}
    for name, path in mapping.items():
        require(digest(path) == summary['sha256'][name], f'Hash mismatch for {name}')
    require(digest(LOCK / 'oai.sha256') == digest(ROOT / 'dependencies/sources.sha256') ==
            read('versions.json')['oai_selection_sha256'] and
            digest(LOCK / 'oai.txt') == digest(ROOT / 'dependencies/modules.txt'), 'OAI selection mismatch')
    oai = read('oai.json')
    require(set(lines(LOCK / 'oai.txt')) == oai.keys() and len(oai) == 2057 and
            set(lines(LOCK / 'oai.sha256')) == {f'{h}  {relative(m, ".lean").as_posix()}' for m,h in oai.items()},
            'OAI source list mismatch')
    anchors = lines(LOCK / 'anchors.txt')
    check_anchors(lines(EVIDENCE / 'signatures.txt'), anchors)
    audit = lines(LOCK / 'audit.txt')
    require(len(audit) == len(set(audit)) == 2947 and set(audit) == set(base + ext + lines(LOCK / 'extra.txt'))
            and set(audit) - project.keys() <= oai.keys(), 'Audit scope')
    rows, names, helpers = {}, defaultdict(list), set()
    data = lines(EVIDENCE / 'declarations.tsv')
    require(data[0].split('\t') == 'module name kind private internal unsafe partial axioms'.split(), 'Ledger header')
    for row in data[1:]:
        m, n, kind, private, internal, unsafe, partial, ax = row.split('\t')
        require((m,n) not in rows and kind in {'theorem','definition','inductive','constructor','recursor'}
                and {private, internal, partial} <= {'true','false'} and unsafe == 'false', f'Invalid record: {m} {n}')
        require(not ax or set(ax.split(',')) <= STANDARD, f'Unapproved axiom: {n}')
        if partial == 'true':
            require(kind == 'definition' and internal == 'true' and n.endswith('._unsafe_rec'), f'Partial: {n}')
            helpers.add((m,n))
        rows[m,n] = (kind, ax)
        names[n].append(m)
    require(len(rows) == 57100 and len(names) == 57037 and len(helpers) == 41 and
            {tuple(x.split('\t')) for x in lines(EVIDENCE / 'helpers.tsv')} == helpers, 'Ledger totals')
    require({m for m,n in rows} <= set(audit), 'Unknown module in ledger')
    for n, ms in names.items():
        if len(ms) > 1:
            require(rows[ms[0],n][0] == 'theorem' and len({rows[m,n] for m in ms}) == 1,
                    f'Unexpected duplicate: {n}')
    index = records('anchors.json')
    require(len(anchors) == len(index) == 24 and set(anchors) == index.keys(), 'Anchor selection')
    for n, (m, k, ax) in index.items():
        require(rows[m,n] == (k, ax) and k == 'theorem' and set(ax.split(',')) == STANDARD,
                f'Wrong anchor entry: {n}')
    passed, ledger = check_transcript(EVIDENCE / 'replay.log', base, ext)
    seq = ''.join(f'{m}\t{n}\n' for m in passed for n in ledger[m])
    require(sha256(seq.encode()).hexdigest() == summary['sha256']['names.tsv'], 'Replay order or names')
    for scope, mods in [('project',set(project)), ('kernel',set(passed)), ('audit',set(audit))]:
        vals = [(n,k) for (m,n),(k,a) in rows.items() if m in mods]
        totals = dict(modules=len(mods), declaration_rows=len(vals), unique_names=len(set(vals)),
                      theorem_rows=sum(k=='theorem' for n,k in vals),
                      unique_theorems=sum(k=='theorem' for n,k in set(vals)), skipped_theorems=0,
                      unsafe_rec_helpers=sum(m in mods for m,n in helpers), axioms=sorted(STANDARD))
        require(all(summary[scope][k] == v for k,v in totals.items()), f'Inconsistent counts: {scope}')
        print(f"{scope}: {len(mods)} modules, {len(vals)} declaration rows, {totals['unique_theorems']} unique theorems")
    print('PASS: archived records agree. This is not fresh elaboration or kernel replay.')


if __name__ == '__main__':
    main()

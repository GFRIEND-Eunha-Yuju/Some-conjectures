#!/usr/bin/env python3
"""Audit compiled Lean modules. Compare raw and imported declarations to the release."""
import argparse
import collections
import re
import subprocess
from pathlib import Path

from build import LOCK, ROOT, environment, read, relative, require, verify

EVIDENCE = ROOT / 'evidence'
SCRIPTS = ROOT / 'scripts'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def lines(p):
    return p.read_text(encoding='utf8').splitlines()


def records(log, mark):
    data = lines(log)
    require(data.count(mark) == 1 and not any(re.search(r'\b(?:warning|error):', l) for l in data),
            f'Bad compiler output: {log}')
    end = data.index(mark)
    return [l.split('\t') for l in data[:end]], data[end+1:]


def check_anchors(tail, anchors):
    text = '\n'.join(tail)
    deps = re.findall(r"(?m)^'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    require([n for n, _ in deps] == anchors, 'Missing or unexpected axiom reports')
    for n, a in deps:
        require(re.search(r'(?m)^@?' + re.escape(n) + r'\s*:', text) and
                set(re.split(r',\s*', a)) == STANDARD, f'Anchor failure: {n}')
    require(tail == lines(EVIDENCE / 'signatures.txt'), 'Printed signatures differ')


def check_outputs(work, mods, project, lib, anchors):
    counts, raw, parts, edges = {}, {}, collections.defaultdict(list), collections.defaultdict(list)
    data, tail = records(work / 'Inventory60.lean.log', 'INVENTORY_DONE')
    require(not tail, 'Unexpected output after inventory')
    for tag, m, *values in data:
        if tag == 'PART':
            parts[m].append(Path(values[0]).resolve(strict=True))
        elif tag == 'EDGE':
            edges[m].append(values[0])
        elif tag == 'COUNT':
            require(m not in counts, f'Repeated module: {m}')
            counts[m] = int(values[0])
        else:
            name, *flags = values
            require(tag == 'NAME' and (m, name) not in raw and len(flags) == 4 and
                    set(flags) <= {'true', 'false'}, f'Bad inventory row: {m} {name}')
            raw[m, name] = flags
    require(list(counts) == mods and set(parts) == set(mods) and set(edges) == set(mods),
            'Inventory module mismatch')
    require({m: edges[m] for m in project} == read('imports.json'), 'Project import graph changed')
    paths, imported, rows, names = {}, {}, {}, {}
    data, tail = records(work / 'Audit60.lean.log', 'JOINT_DONE')
    check_anchors(tail, anchors)
    for tag, m, *values in data:
        if tag == 'PATH':
            require(m not in paths, f'Multiple paths for {m}')
            paths[m] = Path(values[0]).resolve(strict=True)
        elif tag == 'NEW':
            require(m not in imported, f'Duplicate group: {m}')
            imported[m] = int(values[0])
        else:
            n, *flags, kind, ax = values
            require(tag == 'DECL' and flags == raw[m, n] and (m, n) not in rows, f'Bad row: {m} {n}')
            require(kind != 'axiom' and (not ax or set(ax.split(',')) <= STANDARD), f'Bad axioms: {m} {n}')
            require('true' not in flags[-2:] or (kind == 'definition' and n.endswith('._unsafe_rec')
                    and flags[-3:] == ['true', 'false', 'true']), f'Unexpected exception: {m} {n}')
            require(names.setdefault(n, (kind, ax)) == (kind, ax), f'Name conflict: {n}')
            rows[m, n] = '\t'.join([m, n, kind, *flags, ax])
    require(all(names[n][0] == 'theorem' for n in anchors), 'Not all anchors are theorems')
    require(counts == imported and collections.Counter(m for m, n in rows) == collections.Counter(counts),
            'Declaration counts differ')
    require(rows.keys() == raw.keys() and len(rows) == 57100 and len(names) == 57037, 'Incomplete inventory')
    for m in mods:
        p = paths[m]
        if m in project:
            require(p == (lib / relative(m, '.olean')).resolve(strict=True), f'Wrong project object: {m}')
        files = [Path(str(p)+s) for s in ('', '.server', '.private')]
        require(parts[m] == [f.resolve() for f in files if f.exists()] and set(edges[m]) <= paths.keys(),
                f'Missing object part or dependency: {m}')
    expected = lines(EVIDENCE / 'declarations.tsv')
    require(expected[0] == 'module\tname\tkind\tprivate\tinternal\tunsafe\tpartial\taxioms' and
            sorted(expected[1:]) == sorted(rows.values()), 'Declaration ledger changed')
    print(f'PASS: {len(mods)} modules; {len(rows)} declaration rows; {len(names)} names; {len(anchors)} anchors.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lib', type=Path, default=ROOT / '.build/lib')
    parser.add_argument('--work', type=Path, default=ROOT / '.audit')
    args = parser.parse_args()
    work = args.work.resolve()
    lib = args.lib.resolve(strict=True)
    project = verify()
    mods = lines(LOCK / 'audit.txt')
    anchors = lines(LOCK / 'anchors.txt')
    extra = lines(LOCK / 'extra.txt') + lines(LOCK / 'late.txt')
    require(len(set(anchors)) == len(anchors) == 24 and len(set(mods)) == len(mods) == 2947 and
            set(mods) == project.keys() | set(extra) and set(extra) <= set(read('oai.json')),
            'Invalid audit selection')
    env = environment(lib)
    work.mkdir(parents=True, exist_ok=False)
    (work / 'all.txt').write_text(''.join(m+'\n' for m in mods))
    (work / 'Inventory60.lean').write_bytes((SCRIPTS / 'Inventory60.lean').read_bytes())
    source = 'import Lean\n' + ''.join(f'import {m}\n' for m in mods) + (SCRIPTS / 'Joint60.in').read_text()
    source += ''.join(f'\n#check @{a}\n#print axioms {a}\n' for a in anchors)
    (work / 'Audit60.lean').write_text(source)
    for file in ['Inventory60.lean', 'Audit60.lean']:
        log = work / (file + '.log')
        print(f'Running {file} (log: {log})', flush=True)
        with log.open('xb') as f:
            subprocess.run(['lean', '-DwarningAsError=true', '-j1', '-s65536', file], cwd=work,
                           env=env, stdout=f, stderr=subprocess.STDOUT, check=True)
    check_outputs(work, mods, project, lib, anchors)


if __name__ == '__main__':
    main()

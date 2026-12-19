#!/usr/bin/env python3
"""Reproduce both phases of the recorded joint Lean kernel replay, or check its public transcript."""
import argparse
from collections import defaultdict
from pathlib import Path
import shutil
import subprocess

from build import ROOT, LOCK, digest, environment, read, relative, require, verify

EVIDENCE = ROOT / 'evidence'
SCRIPTS = ROOT / 'scripts'


def lines(p):
    return p.read_text(encoding='utf8').splitlines()


def inputs():
    project = verify()
    base = lines(LOCK / 'base.txt')
    extension = lines(LOCK / 'extension.txt')
    late = lines(LOCK / 'late.txt')
    require(len(base) == 2104 and len(extension) == 693 and len(late) == 2 and
            extension[:2] == late and len(set(base + extension)) == 2797 and
            set(base + extension[2:]) == project.keys() and set(late) <= set(read('oai.json')),
            'Unexpected replay inputs')
    return base, extension


def check_transcript(log, base, extension):
    allmods = set(base + extension)
    ledger = defaultdict(dict)
    exceptions = set()
    for row in lines(EVIDENCE / 'declarations.tsv')[1:]:
        m, n, kind, private, internal, unsafe, partial, axioms = row.split('\t')
        if m not in allmods:
            continue
        require(n not in ledger[m] and kind != 'axiom' and unsafe == 'false', f'Invalid row: {m} {n}')
        if partial == 'true':
            require(internal == 'true' and kind == 'definition' and n.endswith('._unsafe_rec'),
                    f'Bad exclusion: {m} {n}')
            exceptions.add((m, n))
        ledger[m][n] = kind, axioms
    require(len(exceptions) == 37, 'Wrong helper count')
    overlaps = {(m, n): origin for m, n, origin in [r.split('\t') for r in lines(EVIDENCE / 'overlap.tsv')[1:]]}
    seen, skipped, passed, prior = {}, set(), [], set()
    boundary = False
    group = None
    total = 0
    edges = read('imports.json')
    transcript = lines(log)
    require(transcript[0] == 'external modules 13320, project modules 2104', 'Unexpected initial environment')
    for row in transcript[1:-1]:
        if row == 'BASE_PASS 2104 42679':
            require(not boundary and group is None and prior == set(base) and total == 42679, 'Bad phase transition')
            boundary = True
            continue
        tag, m, n, *rest = row.split('\t')
        require(m in allmods and m not in prior and group in (None, m) and (m in base) != boundary,
                f'Module order: {row}')
        group = m
        if tag == 'PASS':
            require(not rest and len(ledger[m]) == int(n), f'Bad module size: {m}')
            if m in edges:
                require(set(edges[m]) & allmods <= prior, f'Unresolved import: {m}')
            prior.add(m)
            passed.append(m)
            total += int(n)
            group = None
        elif tag == 'SKIP':
            require(not rest and (m, n) in exceptions - skipped, f'Bad skip: {row}')
            skipped.add((m, n))
        else:
            require(tag == 'OVERLAP' and n in ledger[m] and (m, n) not in seen and
                    rest == [overlaps[m, n], 'true', 'true'], f'Bad overlap: {row}')
            seen[m, n] = rest[0]
    require(group is None and boundary and prior == allmods and passed[len(base):] == extension,
            'Incomplete kernel coverage')
    require(skipped == exceptions and seen == overlaps and total == 50861, 'Incorrect totals')
    require(transcript[-1] == f'DONE modules={len(passed)} declarations={total} overlapping={len(seen)} unsafe_or_partial={len(skipped)}',
            'Unexpected final replay record')
    return passed, ledger


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lib', type=Path, default=ROOT / '.build/lib')
    p.add_argument('--work', type=Path, default=ROOT / '.replay')
    p.add_argument('--transcript-only', action='store_true', help='No Lean execution; inspect the archived run')
    args = p.parse_args()
    base, ext = inputs()
    reference = EVIDENCE / 'replay.log'
    check_transcript(reference, base, ext)
    print('Recorded transcript reconciled (not a new kernel run).', flush=True)
    if args.transcript_only:
        return
    lib = args.lib.resolve(strict=True)
    env = environment(lib)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    for src, target in [('base.txt', 'modules.txt'), ('extension.txt', 'extension.txt'), ('preload.txt', 'preload.txt')]:
        shutil.copyfile(LOCK / src, work / target)
    shutil.copyfile(SCRIPTS / 'Joint60.lean', work / 'Joint60.lean')
    log = work / 'replay.log'
    print(f'Checking 2797 modules in a single evolving kernel. Output: {log}', flush=True)
    with log.open('xb') as out:
        subprocess.run(['lean', '-j1', '-s65536', '-DwarningAsError=true', 'Joint60.lean'],
                       cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)
    passed, ledger = check_transcript(log, base, ext)
    require(lines(work / 'names.tsv') == [f'{m}\t{n}' for m in passed for n in ledger[m]], 'Name order changed')
    require(digest(work / 'imports.tsv') == digest(EVIDENCE / 'imports.tsv'), 'Replay imports changed')
    paths = {}
    for row in lines(work / 'resolved.tsv'):
        scope, name, file = row.split('\t')
        if file.endswith('.olean'):
            require(name not in paths, f'Ambiguous module: {name}')
            paths[name] = scope, Path(file).resolve(strict=True)
    require(len(paths) == 16117 and {m for m, (scope, _) in paths.items() if scope == 'project'} == set(passed),
            'Resolved set changed')
    for m in read('project.json'):
        require(paths[m][1] == (lib / relative(m, '.olean')).resolve(strict=True), f'Unexpected object: {m}')
    require(digest(log) == digest(reference), 'Transcript differs from reference')
    verify()
    print('PASS: joint kernel replay, 2797 modules, 50861 rows, zero theorem skips.')


if __name__ == '__main__':
    main()

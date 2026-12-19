#!/usr/bin/env python3
"""Rebuild the project in a fresh tree. Python 3.10+, Lean 4.34.1 on Linux."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse
import graphlib
import hashlib
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / 'locks'
SRC = ROOT / 'src'


def read(name):
    return json.loads((LOCK / name).read_text())


def relative(name, ext):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*', name):
        raise ValueError(f'Unexpected module name {name!r}')
    return Path(*name.split('.')).with_suffix(ext)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def verify():
    sources = read('project.json')
    imports = read('imports.json')
    ordered = (LOCK / 'modules.txt').read_text().splitlines()
    require(len(ordered) == len(sources) == 2795 and set(ordered) == imports.keys() == sources.keys(),
            'Inconsistent project module sets')
    require(set(SRC.rglob('*.lean')) == {SRC / relative(m, '.lean') for m in sources},
            'Missing or unexpected Lean source')
    graph = {}
    for m in ordered:
        f = SRC / relative(m, '.lean')
        require(not f.is_symlink() and digest(f) == sources[m], f'Source mismatch: {m}')
        needed = set(imports[m]) & sources.keys()
        require(needed <= graph.keys(), f'Non-topological order at {m}')
        graph[m] = needed
    print('Verified source hashes and project DAG:', len(graph), flush=True)
    return graph


def environment(out):
    version = subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True).strip()
    require(version == read('versions.json')['lean'], f'Wrong Lean: {version}')
    external = [str(Path(p).resolve(strict=True)) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    require(external and all(Path(p).is_dir() for p in external), 'Set LEAN_PATH to the dependency roots')
    return dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join([str(out), *external]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify-only', action='store_true')
    parser.add_argument('--out', type=Path, default=ROOT / '.build')
    parser.add_argument('-j', '--jobs', type=int, default=2)
    args = parser.parse_args()
    graph = verify()
    if args.verify_only:
        return
    require(args.jobs > 0, 'Expected positive job count')
    work = args.out.resolve()
    out = work / 'lib'
    env = environment(out)
    work.mkdir(parents=True, exist_ok=False)
    out.mkdir()
    (work / 'logs').mkdir()
    for name in graph:
        for d in env['LEAN_PATH'].split(os.pathsep)[1:]:
            require(not (Path(d) / relative(name, '.olean')).exists(),
                    f'Project module in external search path: {name}')
    # All outputs are new. No successful compile can pick up a stale local dependency.
    def compile_one(m):
        target = out / relative(m, '.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        log = work / 'logs' / (m + '.log')
        cmd = ['lean', '-DwarningAsError=true', '-j1', '-s65536', '-o', str(target), str(relative(m, '.lean'))]
        with log.open('xb') as f:
            result = subprocess.run(cmd, cwd=SRC, env=env, stdout=f, stderr=subprocess.STDOUT)
        if result.returncode or not target.is_file():
            raise RuntimeError(f'{m}: {log}\n{log.read_text()[-1400:]}')
        return digest(target)

    topo = graphlib.TopologicalSorter(graph)
    topo.prepare()
    pending = []
    running = {}
    outputs = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while topo.is_active():
            pending.extend(topo.get_ready())
            while pending and len(running) < args.jobs:
                m = pending.pop()
                running[pool.submit(compile_one, m)] = m
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                m = running.pop(future)
                outputs[m] = future.result()
                topo.done(m)
                print(f'[{len(outputs)}/{len(graph)}] {m}', flush=True)
    require(outputs.keys() == graph.keys(), 'Incomplete build')
    verify()
    (work / 'objects.json').write_text(json.dumps(outputs, sort_keys=True, indent=2) + '\n')
    subprocess.run(['lean', '-DwarningAsError=true', '-j1', '-s65536', 'scripts/Check.lean'],
                   cwd=ROOT, env=env, check=True)


if __name__ == '__main__':
    main()

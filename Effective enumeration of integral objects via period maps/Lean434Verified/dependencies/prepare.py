#!/usr/bin/env python3
"""Check or build the pinned OAI selection using installed Lean and mathlib."""
import argparse
import hashlib
import json
import os
import re
import subprocess as sp
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
OAI = '0a7d702ba75db81ba09de7600adeefcd637588c1'
MATHLIB = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
LEAN = '5045d0056413266e57c625dcd7c365b10e377c52'
TOOLCHAIN = 'd5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b'
MODULES = '674d7cbbd5dd529232e8e8ad60eb3be5938398f91aaee0750167c48ab0ee8997'
SOURCES = 'd08aa3f367c906307eacec925a9effe575db8ee72ed936cb1812ff71683929f8'
SMOKE = 'OAI.NumberTheory.Transcendence.Eff.Coefficients'
FLAGS = ['-j1', '-s65536', '-DautoImplicit=false']


def require(ok, message):
    if not ok:
        raise ValueError(message)


def checked(path, expected):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == expected, f'SHA-256 mismatch: {path}')
    return data


def read(*cmd, **kwargs):
    return sp.check_output(cmd, text=True, **kwargs).strip()


def revision(folder, expected, *, clean=False):
    require((folder / '.git').exists(), f'Expected a Git checkout: {folder}')
    actual = read('git', '-C', folder, 'rev-parse', 'HEAD')
    require(actual == expected, f'{folder.name}: expected {expected}, got {actual}')
    if clean:
        changes = read('git', '-C', folder, 'status', '--porcelain', '--untracked-files=no')
        require(not changes, f'Tracked changes in {folder.name}')


def dependencies(src, math):
    if (src / 'lakefile.lean').exists():  # Not present in a minimal source snapshot.
        checked(src / 'lakefile.lean',
                'ee45fe3b2f1ecf8fbdb0513b00fc6ed9195a612db9327cd76fc9b792de63190f')
    checked(math / 'lakefile.lean',
            '274e720ccc7dbabeb9fbf362290dc7e5ed2c5175fbade0ef20cc19b1331affaf')
    for root in (src, math):
        checked(root / 'lean-toolchain', TOOLCHAIN)
    oai = checked(src / 'lake-manifest.json',
                  'b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168')
    pins = {p['name']: p['rev'] for p in json.loads(oai)['packages']}
    require(pins['mathlib'] == MATHLIB, 'OAI mathlib pin mismatch')
    revision(math, MATHLIB, clean=True)
    manifest = checked(math / 'lake-manifest.json',
                       '8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67')
    libs = [math / '.lake/build/lib/lean']
    for p in sorted(json.loads(manifest)['packages'], key=lambda x: x['name']):
        name = p['name']
        dep = math / '.lake/packages' / name
        require(pins[name] == p['rev'], f'Conflicting pin: {name}')
        revision(dep, p['rev'], clean=True)
        lib = dep / '.lake/build/lib/lean'
        if lib.is_dir() or name != 'Cli':  # Cli is not needed by this selection.
            libs.append(lib)
    for lib in libs:
        require(lib.is_dir(), f'Missing compiled library: {lib}')
        require(not (lib / 'OAI').exists(), f'Unexpected OAI cache in {lib}')
    print(f'Checked mathlib {MATHLIB} and {len(libs)-1} compiled package paths.')
    return libs


def plan(args, src, lean, libs):
    names = checked(args.modules, MODULES).decode('ascii').splitlines()
    rows = checked(args.hashes, SOURCES).decode('ascii').splitlines()
    require(len(names) == len(rows) == 2057 and names == sorted(set(names)), 'Invalid selection')
    paths = {}
    for name, row in zip(names, rows):
        require(re.fullmatch(r'OAI(?:\.[A-Za-z0-9_]+)+', name), f'Invalid module: {name}')
        digest, rel = row.split('  ')
        require(rel == name.replace('.', '/') + '.lean', f'Unexpected source: {rel}')
        checked(src / rel, digest)
        paths[name] = Path(rel)
    # Use Lean's header parser, not a regex. No module is elaborated here.
    data = ''.join(p.as_posix() + '\n' for p in paths.values())
    headers = json.loads(read(lean, '--deps-json', '--stdin', cwd=src, input=data))['imports']
    require(len(headers) == len(names), 'Incomplete header scan')
    graph, external = {}, set()
    for name, row in zip(names, headers):
        require(not row['errors'], f"{name}: {row['errors']}")
        imports = {i['module'] for i in row['result']['imports']}
        graph[name] = sorted(m for m in imports if m.startswith('OAI.'))
        for dep in graph[name]:
            require(dep in paths, f'Unlisted import: {name} -> {dep}')
        external.update(imports - set(graph[name]))
    core = Path(read(lean, '--print-libdir'))
    for dep in sorted(external):
        root = {'Mathlib': libs[0], 'Lean': core, 'Init': core}.get(dep.split('.')[0])
        require(root and (root / (dep.replace('.', '/') + '.olean')).is_file(),
                f'Unsupported or missing dependency: {dep}')
    order = list(TopologicalSorter(graph).static_order())
    edges = sum(map(len, graph.values()))
    require((edges, len(external)) == (4828, 920),
            'Unexpected dependency graph size')
    print(f'Checked {len(order)} OAI sources, {edges} edges, '
          f'{len(external)} distinct external imports. Acyclic and OAI-closed.', flush=True)
    return graph, paths


def schedule(graph, jobs, compile_one):
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    waiting, running = [], {}
    with ThreadPoolExecutor(jobs) as pool:
        while sorter.is_active():
            waiting.extend(sorter.get_ready())
            while waiting and len(running) < jobs:
                name = waiting.pop()
                running[pool.submit(compile_one, name)] = name
            for job in wait(running, return_when=FIRST_COMPLETED).done:
                job.result()
                name = running.pop(job)
                yield name
                sorter.done(name)


def build(args, src, repo, lean, graph, paths, libs):
    out = args.build_dir.resolve()
    for root in (src, repo, args.mathlib.resolve()):
        require(out != root and root not in out.parents, 'Build outside the input checkouts')
    if args.smoke:
        graph = {m: graph[m] for m in [*graph[SMOKE], SMOKE]}
        require(len(graph) == 2, 'Unexpected smoke selection')
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), 'Build directory must be empty')
    lib = out / 'lib/lean'
    lib.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *libs])))

    def compile_one(name):
        print('Building', name, flush=True)
        rel = paths[name]
        obj = lib / rel.with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        sp.run([lean, *FLAGS, '-o', obj, rel], cwd=src, env=env, check=True)
        require(obj.stat().st_size > 0, f'Empty output: {name}')

    with (out / 'built.txt').open('x') as log:
        for name in schedule(graph, args.jobs, compile_one):
            print(name, file=log, flush=True)
    print(f'Built {len(graph)} OAI modules. Library: lib/lean under --build-dir.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checkout', type=Path, required=True, help='openai/math root or its lean subdirectory')
    p.add_argument('--mathlib', type=Path, required=True, help='prepared mathlib4 checkout')
    p.add_argument('--lean', default='lean', help='installed Lean executable')
    p.add_argument('--modules', type=Path, default=HERE / 'modules.txt')
    p.add_argument('--hashes', type=Path, default=HERE / 'sources.sha256')
    p.add_argument('--build-dir', type=Path, help='new or empty directory')
    p.add_argument('--jobs', type=int, default=1, help='maximum simultaneous Lean processes')
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true', help='preflight only (default)')
    mode.add_argument('--smoke', action='store_true', help='build one two-module dependency chain')
    mode.add_argument('--build', action='store_true', help='build the full selection')
    args = p.parse_args()
    if args.jobs < 1 or ((args.build or args.smoke) and not args.build_dir):
        p.error('Use positive --jobs and supply --build-dir for --smoke or --build')
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT'):
        os.environ.pop(key, None)
    os.environ.update(GIT_OPTIONAL_LOCKS='0', GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='')
    src = args.checkout.resolve()
    if (src / 'lean/OAI').is_dir():
        src = src / 'lean'
    repo = src.parent if src.name == 'lean' and not (src / '.git').exists() else src
    if (repo / '.git').exists():
        revision(repo, OAI)
    else:
        print('No OAI Git metadata; checking the pinned source snapshot by content.')
    # Resolve any elan shim once, before changing to the source directory.
    lean = Path(read(args.lean, '--print-prefix')) / 'bin/lean'
    require(read(lean, '--githash') == LEAN, 'Wrong Lean revision')
    print(read(lean, '--version'))
    lake = read(lean.with_name('lake'), '--version')
    require(lake == 'Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)', 'Wrong bundled Lake')
    print(lake)
    libs = dependencies(src, args.mathlib.resolve())
    graph, paths = plan(args, src, lean, libs)
    if args.build or args.smoke:
        build(args, src, repo, lean, graph, paths, libs)


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, sp.CalledProcessError) as error:
        sys.exit(f'Error: {error}')

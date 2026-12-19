#!/usr/bin/env python3
"""Check source imports with Lean's header parser, without loading project objects."""
import json
import subprocess

from build import ROOT, SRC, read, relative, require, verify


def main():
    graph = verify()
    lean = subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True).strip()
    require(lean == read('versions.json')['lean'], f'Wrong Lean: {lean}')
    paths = ''.join(relative(m, '.lean').as_posix() + '\n' for m in graph)
    report = subprocess.check_output(['lean', '-j1', '--deps-json', '--stdin'],
                                     input=paths, text=True, cwd=SRC)
    headers = json.loads(report)['imports']
    require(len(headers) == len(graph), 'Incomplete header scan')
    expected = read('imports.json')
    support = read('oai.json')
    for m, row in zip(graph, headers):
        require(not row['errors'], f"Header errors: {m}: {row['errors']}")
        imports = [e['module'] for e in row['result']['imports']]
        require(imports == expected[m], f'Import mismatch: {m}')
        for name in imports:
            require(name in graph or name in support or name in {'Init', 'Mathlib'} or name.startswith('Mathlib.'),
                    f'Unexpected external dependency: {m} -> {name}')
    print(f'PASS: {len(graph)} source headers, {sum(map(len, expected.values()))} import records.')


if __name__ == '__main__':
    main()

"""Check the released Q474 sources and recorded evidence offline, using Python 3.10+."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run without Python -O or -OO.")
if sys.argv[1:] not in ([], ["--check"]):
    raise SystemExit("Usage: python3 verify.py [--check]")

ROOT = Path(__file__).resolve().parent
MANIFEST = "a5e83ad08ba69cb27586f7472227b97caab2d25e7e095e71fbaf35977c64641f"
BATCHES = [30, 40, 50, 56, 60, 66, 68, 70, 77, 81, 93, 116, 136, 140, 156, 174, 180, 198, 213, 226, 234]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(raw):
    return sha256(raw).hexdigest()


def unique(pairs):
    result = {}
    for name, value in pairs:
        assert name not in result, name
        result[name] = value
    return result


def hashes(raw, suffix):
    pairs = []
    for line in raw.decode("utf8").splitlines():
        h, name = line.split()
        assert re.fullmatch("[0-9a-f]{64}", h) and name.endswith(suffix), line
        pairs.append((name.removesuffix(suffix).replace("/", "."), h))
    return unique(pairs)


def axioms(raw):
    *entries, total = raw.decode("utf8").splitlines()
    assert total == f"checked theorem count {len(entries)}"
    pairs = []
    for line in entries:
        name, used = re.fullmatch(r"checked (Q474\..+?) #\[(.*)\]", line).groups()
        values = used.split(", ") if used else []
        assert len(values) == len(set(values)) and set(values) <= ALLOWED, line
        pairs.append((name, tuple(values)))
    return unique(pairs)


manifest = (ROOT / "SHA256SUMS").read_bytes()
assert digest(manifest) == MANIFEST, "Unexpected SHA256SUMS"
files = {}
for line in manifest.decode("utf8").splitlines():
    h, name = line.split("  ", 1)
    assert name not in files, name
    raw = (ROOT / name).read_bytes()
    assert digest(raw) == h, f"SHA256 mismatch: {name}"
    files[name] = raw
src = {k for k in files if k.startswith("Q474/") and k.endswith(".lean")}
assert src == {p.relative_to(ROOT).as_posix() for p in (ROOT / "Q474").rglob("*.lean")}
assert len(src) == 731
assert files["lean-toolchain"].strip() == b"leanprover/lean4:v4.34.1"
print(f"SHA-256 verified for {len(files)} files, including {len(src)} Lean modules.")

# Each audit is an independently recorded snapshot. Only the passed subset enters its checker.
check_body = files["evidence/v25/Check.lean"].split(b"\nopen Lean", 1)[1]
history = {}
for i, batch in enumerate(BATCHES, 6):
    prefix = f"evidence/v{i}/"
    assert files[prefix + "axioms.exit"] == files[prefix + "replay.exit"] == b"0\n"
    status = json.loads(files[prefix + "scope.json"], object_pairs_hook=unique)
    mods = status["passed"]
    source_file = (prefix if i < 25 else f"evidence/a{batch}/") + f"inputs-a{batch}.txt"
    inputs = hashes(files[source_file], ".lean")
    assert set(inputs) == set(mods) | set(status["failed"]) | set(status["skipped"])
    assert len(inputs) == sum(map(len, status.values()))
    objects = hashes(files[prefix + "modules.sha256"], ".olean")
    assert set(objects) == set(mods)
    expected = "".join("import " + n + "\n" for n in sorted(mods)).encode()
    assert files[prefix + "Check.lean"] == expected + b"\nopen Lean" + check_body
    direct = [re.fullmatch(r"replaying (Q474\.\S+)", line).group(1)
              for line in files[prefix + "replay.log"].decode().splitlines()]
    inherited = {}
    for line in files.get(prefix + "reused.log", b"").decode().splitlines():
        origin, n, h = line.split()
        j = int(origin[1:])
        assert origin == f"v{j}" and j < i and n not in inherited
        prior = history[j]
        assert n in prior["direct"] and inputs[n] == prior["inputs"][n]
        assert h == objects[n] == prior["objects"][n] and mods[n] == prior["mods"][n]
        inherited[n] = j
    assert Counter(direct + list(inherited)) == Counter(mods.keys())
    declarations = axioms(files[prefix + "axioms.log"])
    history[i] = dict(mods=mods, inputs=inputs, objects=objects, direct=set(direct), axioms=declarations)

    if i == 25:
        assert files["evidence/v25/scope.json"] == files["evidence/a226/result.json"]
        assert len(inputs) == len(mods) == 721 and not status["failed"] and not status["skipped"]
        assert len(direct) == 14 and len(inherited) == 707 and "Q474.Counter.Goel" in direct
        assert set(inherited) == set(history[24]["mods"])
        assert all(objects[n] == history[24]["objects"][n] and mods[n] == history[24]["mods"][n]
                   for n in inherited)
        assert len(declarations) == 3295
        for n in ["Q474.Counter.goel_original_answers", "Q474.Counter.multiplier_counterexample"]:
            assert set(declarations[n]) == ALLOWED
            print(n, list(declarations[n]))
        build = files["evidence/a226/test-a226.log"].decode().splitlines()
        assert build.pop() == "counts 721 0 0"
        assert Counter(line.split()[1] for line in build) == Counter(mods.keys())
        assert Counter(line.split()[0] for line in build) == {"pass": 2, "cached": 719}
        print("a226: 721 passed, 0 failed, 0 skipped. v25: 3295 theorem declarations.")

assert files["evidence/v26/scope.json"] == files["evidence/a234/result.json"]
assert len(inputs) == len(mods) == 731 and not status["failed"] and not status["skipped"]
assert len(direct) == 10 and len(inherited) == 721 and "Q474.Arithmetic.VariableMain" in direct
assert set(inherited) == set(history[25]["mods"])
assert all(objects[n] == history[25]["objects"][n] and mods[n] == history[25]["mods"][n]
           for n in inherited)
assert len(declarations) == 3344
for n in ["Q474.Counter.goel_original_answers", "Q474.Counter.multiplier_counterexample",
          "Q474.Arithmetic.StackField.variable_recurrence_algorithm"]:
    assert set(declarations[n]) == ALLOWED
    print(n, list(declarations[n]))
build = files["evidence/a234/test-a234.log"].decode().splitlines()
assert build.pop() == "counts 731 0 0"
assert Counter(line.split()[1] for line in build) == Counter(mods.keys())
assert Counter(line.split()[0] for line in build) == {"pass": 1, "cached": 730}
print("a234: 731 passed, 0 failed, 0 skipped. v26: 3344 theorem declarations.")

assert all(inputs[n] == h for n, h in history[25]["inputs"].items())
assert history[25]["axioms"].items() <= declarations.items()
upstream = {"OAI.NumberTheory.Transcendence." + n for n in
            ("Eff.DNF", "Eff.QETools", "Geo.SA.EffBaseStep", "Eff.QE")}
log = files["evidence/variable-deps.log"].decode().splitlines()
assert log.pop() == "Build completed successfully (2373 jobs)."
assert Counter(line.split()[3] for line in log) == Counter(upstream)
assert files["evidence/variable-replay.exit"].strip() == b"0"
assert Counter(files["evidence/variable-replay.log"].decode().splitlines()) == Counter(
    "replaying " + n for n in upstream)

# Match build.py's local dependency key. It excludes external package revisions.
closures = {}
computed = {}


def compute(n):
    if n not in computed:
        path = n.replace(".", "/") + ".lean"
        data = files[path]
        assert digest(data) == inputs[n], n
        deps = sorted(set(re.findall(r"(?m)^\s*(?:public\s+)?import\s+(Q474[.\w]*)",
                                     data.decode("utf8"))))
        key = digest(data + b"4.34.1-r1" + "".join(compute(d) for d in deps).encode())
        assert key == mods[n], n
        computed[n] = key
        closures[n] = {n}.union(*(closures[d] for d in deps))
    return computed[n]


for n in mods:
    compute(n)
count = 0
for n, j in inherited.items():
    prior = history[j]
    for d in closures[n]:
        assert (inputs[d], mods[d], objects[d]) == (
            prior["inputs"][d], prior["mods"][d], prior["objects"][d]), (n, d, j)
        count += 1
print(f"v26: {len(direct)} direct, {len(inherited)} reused, {count} comparisons including dependencies.")
print("OK: source bytes and published receipts agree. No Lean process was run.")

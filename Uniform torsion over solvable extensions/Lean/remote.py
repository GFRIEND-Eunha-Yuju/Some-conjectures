#!/usr/bin/env python3
"""Incremental Q473 build on the Linux VPS. Run from the source checkout.

    JOBS=4 python3 remote.py
    TARGETS='Q473.Group.Eigenline Q473/Limit/Assembly.lean' python3 remote.py

TARGETS accepts spaces or commas. Empty means every source, including Q473.lean
when present. Change CACHE_SALT after replacing indirect external dependencies
in place. Set REBUILD=1 to ignore previous successes. Exit 0 means all selected
modules and their local imports succeeded. Logs are relative to this file.
"""

import collections
import concurrent.futures as futures
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


OUT = Path(".lake/build/lib/lean")
LOG = Path("logs")


def digest(*parts):
    return hashlib.sha256(json.dumps(parts, sort_keys=True).encode()).hexdigest()


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def imports(data):
    """Read the import header, ignoring line comments and nested block comments."""
    text = data.decode("utf-8-sig")
    header = []
    depth = 0
    pos = 0
    # Inside /- ... -/, '--' has no special meaning.
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
            header.append(" ")
        elif depth and text.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif not depth and text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        else:
            if not depth:
                header.append(text[pos])
            pos += 1
    words = iter("".join(header).split())
    for word in words:
        if word in {"module", "prelude", "public", "private", "meta"}:
            continue
        if word != "import":
            break
        name = next(words, "")
        if name == "all":
            name = next(words, "")
        if name:
            yield name


def scan():
    sources = {}
    for path in sorted(Path("Q473").rglob("*.lean")) + [Path("Q473.lean")]:
        if path.is_file():
            name = ".".join(path.with_suffix("").parts)
            data = path.read_bytes()
            sources[name] = (path, hashlib.sha256(data).hexdigest(), set(imports(data)))
    if not sources:
        raise ValueError("no Q473 sources found")
    targets = set()
    for raw in re.split(r"[\s,]+", os.getenv("TARGETS", "").strip()):
        if not raw:
            continue
        name = raw.replace("\\", "/")
        if name.startswith("./"):
            name = name[2:]
        if name.endswith(".lean"):
            name = name[:-5]
        name = name.replace("/", ".")
        if name not in sources:
            raise ValueError("unknown TARGETS entry " + raw)
        targets.add(name)
    todo = list(targets or sources)
    deps = {}
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        deps[m] = {d for d in sources[m][2] if d == "Q473" or d.startswith("Q473.")}
        todo.extend(d for d in deps[m] if d in sources)
    return sources, deps


def external(name, roots):
    for root in roots:
        path = root / (name.replace(".", "/") + ".olean")
        if path.is_file():
            return str(path.resolve()), sha(path)
    return None  # The Lean sysroot is identified separately by lean --version.


def artifacts(out):
    # New module-system builds may also emit visibility-specific companions.
    result = {}
    for suffix in ("", ".private", ".server"):
        path = Path(str(out) + suffix)
        if path.is_file() and path.stat().st_size:
            result[suffix] = sha(path)
    return result


def build(source, source_hash, key):
    out = OUT / source.with_suffix(".olean")
    log = LOG / source.with_suffix(".log")
    marker = out.with_suffix(".success.json")
    log.parent.mkdir(parents=True, exist_ok=True)
    out.parent.mkdir(parents=True, exist_ok=True)
    if os.getenv("REBUILD") != "1" and marker.is_file():
        try:
            old = json.loads(marker.read_text(encoding="utf-8"))
            if (old["key"] == key and "" in old["outputs"]
                    and old["outputs"] == artifacts(out) and sha(source) == source_hash):
                return "CACHED", digest(key, old["outputs"]), ""
        except (KeyError, TypeError, ValueError, OSError):
            pass
    if marker.exists():
        marker.unlink()
    # Never mistake an earlier output for a successful new compilation.
    for suffix in ("", ".private", ".server"):
        path = Path(str(out) + suffix)
        if path.exists():
            path.unlink()
    cmd = ["lean", "-j", "1", "-o", str(out), str(source)]
    with log.open("w", encoding="utf-8") as stream:
        print("$", *cmd, file=stream, flush=True)
        rc = subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT).returncode
        outputs = artifacts(out) if rc == 0 else {}
        if rc or "" not in outputs or sha(source) != source_hash:
            reason = "exit=" + str(rc) if rc else "missing output or source changed during build"
            print(reason, file=stream, flush=True)
            return "FAILED", None, reason
    tmp = marker.with_suffix(".tmp")
    tmp.write_text(json.dumps({"key": key, "outputs": outputs}), encoding="utf-8")
    tmp.replace(marker)
    return "OK", digest(key, outputs), ""


def run(report):
    jobs = int(os.getenv("JOBS", "4"))
    if jobs < 1:
        raise ValueError("JOBS must be positive")
    sources, deps = scan()
    roots = [Path(s) for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s]
    OUT.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [OUT.resolve()] + roots))
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    base = digest("q473-lean-j1-v1", version, os.environ["LEAN_PATH"], os.getenv("CACHE_SALT", ""))
    report("BEGIN", version, "JOBS=" + str(jobs), "modules=" + str(len(deps)))
    ext = {}
    for m in deps:
        for d in sources[m][2] - deps[m]:
            if d not in ext:
                ext[d] = external(d, roots)
    waiting = set(deps)
    done, running = {}, {}
    counts = collections.Counter()
    started = collections.Counter()
    users = collections.Counter(d for ds in deps.values() for d in ds)

    def group(m):
        return m.split(".")[1] if m.count(".") >= 2 else "(root)"

    def finish(m, state, fingerprint, reason=""):
        done[m] = fingerprint
        counts[state] += 1
        report(state, m, reason)
        if state == "SKIPPED" or (state == "FAILED" and reason.startswith("missing import")):
            path = LOG / sources[m][0].with_suffix(".log")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(state + " " + reason + "\n", encoding="utf-8")

    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while waiting or running:
            # Remove missing imports and propagate failures even if a cycle is nearby.
            for m in sorted(waiting):
                missing = deps[m] - deps.keys()
                failed = [d for d in deps[m] if d in done and done[d] is None]
                if missing or failed:
                    waiting.remove(m)
                    if missing:
                        finish(m, "FAILED", None, "missing import " + ", ".join(sorted(missing)))
                    else:
                        finish(m, "SKIPPED", None, "blocked by " + ", ".join(sorted(failed)))
            ready = {m for m in waiting if deps[m] <= done.keys() and all(done[d] for d in deps[m])}
            while ready and len(running) < jobs:
                m = min(ready, key=lambda n: (started[group(n)], -users[n], n))
                ready.remove(m)
                waiting.remove(m)
                started[group(m)] += 1
                source, source_hash, names = sources[m]
                key = digest(base, m, source_hash, {d: done[d] if d in deps[m] else ext[d] for d in names})
                report("START", m)
                task = pool.submit(build, source, source_hash, key)
                running[task] = m
            if running:
                complete, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
                for task in complete:
                    m = running.pop(task)
                    try:
                        result = task.result()
                    except Exception as exc:
                        result = "FAILED", None, repr(exc)
                    finish(m, *result)
            elif waiting:
                if any(d in done and done[d] is None for m in waiting for d in deps[m]):
                    continue
                for m in sorted(waiting):
                    finish(m, "SKIPPED", None, "dependency cycle or dependent on one")
                waiting.clear()
    report("END", *(s + "=" + str(counts[s]) for s in ("OK", "CACHED", "FAILED", "SKIPPED")))
    return int(bool(counts["FAILED"] or counts["SKIPPED"]))


def main():
    os.chdir(Path(__file__).resolve().parent)
    LOG.mkdir(exist_ok=True)
    with (LOG / ".build.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit("another Q473 build is running in this directory")
        with (LOG / "summary.txt").open("w", encoding="utf-8") as summary:
            def report(*args):
                line = time.strftime("%Y-%m-%d %H:%M:%S") + " " + " ".join(args).rstrip()
                print(line, file=summary, flush=True)
                print(line, flush=True)

            try:
                return run(report)
            except (ValueError, OSError, subprocess.CalledProcessError) as exc:
                report("ERROR", str(exc))
                return 2


if __name__ == "__main__":
    sys.exit(main())

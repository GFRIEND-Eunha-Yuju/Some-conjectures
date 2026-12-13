# Counting prime pyramids

[Main.lean](Main.lean) proves the second-order logarithmic expansion, the asymptotic for the Nth root, factorial growth on the logarithmic scale and superexponential growth. The definitions of the permutations and their count are in [Base404.lean](Base404.lean).

## Verification

Run these commands in this directory on Linux with elan and Python 3.10 or newer. Use a filesystem that supports long paths.

```bash
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && python3 audit.py Main'
```

The script builds the development in a new directory, checks the reported axiom lists and replays each module against its imports. The archived [audit log](audit.log) records source hashes, theorem dependencies and per-module replay results. See [CREDITS.md](CREDITS.md) and [PFO-PORT.md](PFO-PORT.md) for the mathematical dependencies, adaptations and licences.

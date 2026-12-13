# Squares and nonsquares among powerful Smith numbers

The entry point is [Main.lean](Main.lean). The [verification log](audit.log) lists the source hashes, the axiom dependencies and the kernel replay results.

Use Linux with elan and Python 3.10 or later. Run the following commands from this directory.

```bash
lake update
lake exe cache get
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && python3 audit.py Main > verification.log'
```

[Simultaneous digit sums along squares](JointProof.md)

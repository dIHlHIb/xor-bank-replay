#!/bin/sh
# Run from the repository root. Keep the steps serial.
set -eu
export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
export TMPDIR="$PWD"
lean --version
lean -j1 -DwarningAsError=true Replay.lean
python3 --version
python3 -B check_model.py
python3 -B adi_screen.py
yosys-abc -s -c version
python3 -B synth.py
echo 'PASS'

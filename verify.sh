#!/usr/bin/env bash
set -euo pipefail
lake build
lake env lean -DwarningAsError=true Regression.lean
python3 audit.py
python3 replay.py
python3 checks.py

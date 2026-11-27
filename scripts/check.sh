#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
lake build
# Recheck every project module. Batching bounds peak memory on smaller machines.
find Unsolved -name '*.lean' -print | LC_ALL=C sort |
  sed -e 's|/|.|g' -e 's|\.lean$||' |
  xargs -n 3 lake env leanchecker -v
python3 examples/hadamard_matrices.py
python3 examples/positive_completion.py
python3 examples/anchored_pairs.py
python3 examples/sparse_completion.py
python3 examples/four_row_classifier.py
python3 examples/four_observations_per_row.py

#!/bin/bash
#SBATCH --job-name=d4-three-c309-t1-r19
#SBATCH --partition=agsmall
#SBATCH --time=02:00:00
#SBATCH --mem=16G
#SBATCH --cpus-per-task=1
#SBATCH --output=/CLUSTER/group/nonsofic_existence/msi-d4-three-c309-t1-r19-%j.out

set -euo pipefail
cd /CLUSTER/group/nonsofic_existence
python3 msi-stage/solve-l14-three-winner-boundary.py \
  --carrier-index 309 --target 1 --rotation-index 19

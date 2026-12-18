#!/bin/bash
#SBATCH --job-name=d4-three-c292-300
#SBATCH --partition=agsmall
#SBATCH --array=292-300
#SBATCH --time=02:00:00
#SBATCH --mem=8G
#SBATCH --cpus-per-task=1
#SBATCH --output=/CLUSTER/group/nonsofic_existence/msi-d4-three-c%a-%A.out

set -euo pipefail
cd /CLUSTER/group/nonsofic_existence
python3 msi-stage/solve-l14-three-winner-boundary.py \
  --carrier-index "$SLURM_ARRAY_TASK_ID"

#!/bin/bash
#SBATCH --job-name=d4-three-relative
#SBATCH --partition=agsmall
#SBATCH --time=04:00:00
#SBATCH --mem=8G
#SBATCH --cpus-per-task=1
#SBATCH --output=/CLUSTER/group/nonsofic_existence/msi-d4-three-relative-%j.out

set -euo pipefail
cd /CLUSTER/group/nonsofic_existence
python3 msi-stage/solve-l14-three-winner-boundary.py

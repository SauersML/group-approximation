#!/bin/bash
#SBATCH --job-name=d4-i1412-boundary
#SBATCH --partition=amdsmall
#SBATCH --time=02:00:00
#SBATCH --mem=16G
#SBATCH --cpus-per-task=1
#SBATCH --output=/CLUSTER/group/nonsofic_existence/msi-d4-i1412-boundary-%j.out

set -euo pipefail
cd /CLUSTER/group/nonsofic_existence
python3 msi-stage/enumerate-l14-i1412-boundary.py

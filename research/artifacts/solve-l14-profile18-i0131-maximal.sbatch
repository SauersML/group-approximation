#!/bin/bash
#SBATCH --job-name=l14-p18-i-max
#SBATCH --partition=amdsmall
#SBATCH --time=00:30:00
#SBATCH --mem=4G
#SBATCH --cpus-per-task=1
#SBATCH --output=/CLUSTER/group/nonsofic_existence/msi-l14-profile18-i-max-%j.out

set -euo pipefail
cd /CLUSTER/group/nonsofic_existence
python3 msi-stage/solve-l14-profile18-i0131-maximal.py both

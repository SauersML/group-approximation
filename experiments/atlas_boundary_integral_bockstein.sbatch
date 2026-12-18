#!/bin/bash
#SBATCH --partition=PARTITION
#SBATCH --nodelist=NODE
#SBATCH --cpus-per-task=2
#SBATCH --mem=8G
#SBATCH --time=00:10:00
#SBATCH --output=/CLUSTER/group/atlas_integral_torsion/bockstein-%j.out

cd /CLUSTER/group/atlas_integral_torsion/run/experiments
python3 atlas_boundary_integral_bockstein.py

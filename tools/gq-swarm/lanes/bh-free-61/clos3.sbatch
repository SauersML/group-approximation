#!/bin/bash
#SBATCH -p PARTITION
#SBATCH -c 1
#SBATCH --mem=8G
#SBATCH --time=00:50:00
#SBATCH --job-name=bhf61-clos3
#SBATCH --output=/CLUSTER/group/bhf61/%j.out
cd /CLUSTER/group/bhf61
python3 closure_n.py 3 24 10 300000

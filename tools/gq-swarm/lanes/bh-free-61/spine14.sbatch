#!/bin/bash
#SBATCH -p PARTITION
#SBATCH -c 1
#SBATCH --mem=24G
#SBATCH --time=00:55:00
#SBATCH --job-name=bhf61-spine14
#SBATCH --output=/CLUSTER/group/bhf61/%j.out
cd /CLUSTER/group/bhf61
python3 spine.py 14 4 1500000

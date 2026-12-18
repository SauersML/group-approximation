#!/bin/bash
#SBATCH -p PARTITION
#SBATCH -c 1
#SBATCH --mem=8G
#SBATCH --time=00:50:00
#SBATCH --job-name=bhf61-spine 11 4
#SBATCH --output=/CLUSTER/group/bhf61/%j.out
cd /CLUSTER/group/bhf61
python3 spine 11 4.py  

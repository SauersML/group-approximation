#!/bin/bash
#SBATCH -p ag2tb,msismall
#SBATCH -c 4
#SBATCH --mem=8G
#SBATCH --time=00:30:00
#SBATCH --job-name=bhf18-unfreeze
#SBATCH --output=/CLUSTER/group/bh-free-18/%j.out
cd /CLUSTER/group/bh-free-18
/usr/bin/python3.11 bh_unfreeze.py 4 420 1100

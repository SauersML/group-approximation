#!/bin/bash
#SBATCH -p msismall
#SBATCH -c 1
#SBATCH --mem=4G
#SBATCH --time=00:20:00
#SBATCH --job-name=bhf18-cbj2
#SBATCH --output=/CLUSTER/group/bh-free-18/%j.out
cd /CLUSTER/group/bh-free-18
/usr/bin/python3.11 bh_cbj2.py

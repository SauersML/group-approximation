set -e
pip install -q sympy
timeout 1200 python3 labels.py random
timeout 600 python3 labels.py formula 3
timeout 1800 python3 labels.py formula 4 || true

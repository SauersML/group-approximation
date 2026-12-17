set -e
g++ -O3 -march=native -fopenmp -std=gnu++17 quad.cpp -o quad -lquadmath
echo SIGNS
timeout 900 python3 signs.py 10 || true
echo NEWTON
timeout 300 python3 signs.py 10 newton || true
echo QUAD 40
time ./quad 40
echo QUAD 48
time timeout 3600 ./quad 48

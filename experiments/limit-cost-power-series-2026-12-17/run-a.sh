set -e
g++ -O3 -march=native -fopenmp -std=c++17 series.cpp -o series
echo EXACT
timeout 600 python3 exact.py 12 || true
echo SERIES 20
./series 20
echo SERIES 32
time ./series 32
echo SERIES 40
time timeout 3600 ./series 40

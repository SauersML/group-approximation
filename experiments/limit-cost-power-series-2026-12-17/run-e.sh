set -e
g++ -O2 -std=c++17 finite.cpp -o finite
time timeout 3000 ./finite 62

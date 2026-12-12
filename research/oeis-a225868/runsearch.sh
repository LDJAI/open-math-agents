set -eu
g++ -O3 -std=c++17 sieve.cpp -o sieve -lgmpxx -lgmp
./sieve 1000000000 >survive
python3 probe.py

#include <cstdint>
#include <iostream>
#include <vector>

static std::uint64_t step(std::uint64_t x, std::uint64_t mod) {
  __uint128_t y = static_cast<__uint128_t>(x) * x % mod;
  y = y * ((x + mod - 1) % mod) % mod;
  return static_cast<std::uint64_t>((y + 1) % mod);
}

int main(int argc, char** argv) {
  int bound = argc > 1 ? std::stoi(argv[1]) : 2000000;
  std::vector<bool> composite(bound + 1);
  std::vector<int> primes;
  for (int i = 2; i <= bound; ++i) {
    if (!composite[i]) {
      primes.push_back(i);
      if (1LL * i * i <= bound)
        for (int j = i * i; j <= bound; j += i) composite[j] = true;
    }
  }
  std::vector<int> seen(bound + 1, 0);
  int stamp = 0;
  std::uint64_t total = 0, longest = 0;
  for (int p : primes) {
    ++stamp;
    std::uint64_t mod = static_cast<std::uint64_t>(p) * p;
    std::uint64_t x = 5 % p, x2 = 5 % mod;
    std::uint64_t n = 1;
    while (seen[x] != stamp) {
      seen[x] = stamp;
      if (x == 0) {
        if (x2 == 0) {
          std::cout << "COUNTEREXAMPLE prime=" << p << " index=" << n << '\n';
          return 0;
        }
        break;
      }
      x = step(x, p);
      x2 = step(x2, mod);
      ++n;
    }
    total += n;
    if (n > longest) longest = n;
  }
  std::cout << "none through prime " << bound << "; primes=" << primes.size()
            << "; orbit_steps=" << total << "; longest=" << longest << '\n';
}

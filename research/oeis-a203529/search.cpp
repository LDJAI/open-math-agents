// Exact prefix valuations for the product in OEIS A203529.
// Usage: search N [largest prime]. Omitting the prime bound checks all primes.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        std::cerr << "Usage: search N [largest prime]\n";
        return 2;
    }
    const int length = std::stoi(argv[1]);
    if (length < 1 || length > 10000000) {
        std::cerr << "N must be in [1, 10000000]\n";
        return 2;
    }
    const int prime_limit = argc == 3 ? std::stoi(argv[2]) : length;
    if (prime_limit < 2) {
        std::cerr << "The prime limit must be at least two\n";
        return 2;
    }

    // Even integers from 4 onward suffice to guarantee enough nonprimes here.
    const int sieve_limit = 2 * length + 8;
    std::vector<bool> prime(sieve_limit + 1, true);
    prime[0] = prime[1] = false;
    for (int d = 2; d * d <= sieve_limit; ++d) {
        if (!prime[d]) continue;
        for (int j = d * d; j <= sieve_limit; j += d) prime[j] = false;
    }
    std::vector<int> terms;
    for (int x = 1; static_cast<int>(terms.size()) < length; ++x) {
        if (!prime[x]) terms.push_back(x);
    }

    std::int64_t prime_count = 0;
    std::int64_t power_deficits = 0;
    for (int p = 2; p < length && p <= prime_limit; ++p) {
        if (!prime[p]) continue;
        ++prime_count;
        std::vector<std::int64_t> valuation_surplus(length, 0);
        for (std::int64_t q = p; q <= 2 * terms.back(); q *= p) {
            std::vector<int> residues(q, 0);
            std::int64_t surplus = 0;
            for (int j = 0; j < length; ++j) {
                const int residue = terms[j] % q;
                const int complement = residue == 0 ? 0 : q - residue;
                // New numerator pairs at this power minus its share of j!.
                surplus += residues[complement] - j / q;
                ++residues[residue];
                valuation_surplus[j] += surplus;
                if (surplus < 0) ++power_deficits;
            }
        }
        for (int j = 0; j < length; ++j) {
            if (valuation_surplus[j] < 0) {
                std::cout << "Counterexample n=" << j+1 << ", prime=" << p
                          << ", valuation difference=" << valuation_surplus[j] << '\n';
                return 1;
            }
        }
    }
    std::cout << "Checked n <= " << length << ", c(n)=" << terms.back()
              << ", primes=" << prime_count << ", prefix-prime checks="
              << length * prime_count << ", single-power deficits=" << power_deficits << '\n';
}

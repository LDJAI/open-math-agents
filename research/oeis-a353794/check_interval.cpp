// g++ -O3 -std=c++17 check_interval.cpp -o check_interval
// ./check_interval 160000000
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Natural = std::uint64_t;
using Wide = unsigned __int128;
using Values = std::pair<Wide, Wide>;

static std::vector<int> smallest_factor;
static std::vector<int> primes;
static std::unordered_map<Natural, Values> prime_powers;

static Wide multiply(Wide left, Wide right) {
    Wide result;
    if (__builtin_mul_overflow(left, right, &result))
        throw std::overflow_error("product exceeds 128 bits");
    return result;
}

static void build_sieve(int size) {
    smallest_factor.resize(size);
    for (int i = 2; i < size; ++i) {
        if (!smallest_factor[i]) {
            smallest_factor[i] = i;
            primes.push_back(i);
        }
        for (int p : primes) {
            Natural composite = Natural(i) * p;
            if (composite >= smallest_factor.size() || p > smallest_factor[i]) break;
            smallest_factor[composite] = p;
        }
    }
}

static bool is_prime(Natural n) {
    if (n < smallest_factor.size()) return n >= 2 && smallest_factor[n] == int(n);
    for (Natural p : primes) {
        if (p > n / p) return true;
        if (n % p == 0) return false;
    }
    throw std::runtime_error("insufficient trial primes");
}

static Natural previous_prime(Natural p) {
    if (p == 2) return 1;
    do { --p; } while (!is_prime(p));
    return p;
}

static Natural next_prime(Natural p) {
    do { ++p; } while (!is_prime(p));
    return p;
}

static Wide prime_weight(Natural p) {
    return multiply(p - 1, previous_prime(p));
}

static Wide transform(Natural n) {
    Wide value = 1;
    for (Natural p : primes) {
        if (n < smallest_factor.size()) {
            while (n > 1) {
                Natural r = smallest_factor[n];
                value = multiply(value, prime_weight(r));
                n /= r;
            }
            return value;
        }
        if (p > n / p) break;
        while (n % p == 0) {
            value = multiply(value, prime_weight(p));
            n /= p;
        }
    }
    if (n > 1) {
        if (!is_prime(n)) throw std::runtime_error("unresolved cofactor");
        value = multiply(value, prime_weight(n));
    }
    return value;
}

static Values local_values(Natural p, unsigned exponent, Natural power) {
    if (exponent > 1) {
        const auto it = prime_powers.find(power);
        if (it != prime_powers.end()) return it->second;
    }
    const Natural q = next_prime(p);
    Natural sum = 1;
    Wide denominator = 1;
    for (unsigned i = 0; i < exponent; ++i) {
        Wide extended = multiply(sum, q) + 1;
        if (extended > std::numeric_limits<Natural>::max())
            throw std::overflow_error("divisor sum exceeds 64 bits");
        sum = Natural(extended);
        denominator = multiply(denominator, multiply(p, q - 1));
    }
    Values result{transform(sum), denominator};
    if (exponent > 1) prime_powers.emplace(power, result);
    return result;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("supply the inclusive upper endpoint");
    const long long bound = std::stoll(argv[1]);
    if (bound < 2 || bound > std::numeric_limits<int>::max() - 1024)
        throw std::invalid_argument("endpoint outside sieve index range");
    build_sieve(int(bound) + 1024);
    for (int input = 2; input <= bound; ++input) {
        Natural residual = input;
        Wide numerator = 1, denominator = 1;
        while (residual > 1) {
            const Natural p = smallest_factor[residual];
            unsigned exponent = 0;
            Natural power = 1;
            do {
                residual /= p;
                power *= p;
                ++exponent;
            } while (residual % p == 0);
            const auto values = local_values(p, exponent, power);
            numerator = multiply(numerator, values.first);
            denominator = multiply(denominator, values.second);
        }
        if (numerator % denominator == 0) {
            std::cout << "Counterexample at " << input << '\n';
            return 0;
        }
    }
    std::cout << "Checked 2 through " << bound << " inclusive. No counterexample.\n";
}

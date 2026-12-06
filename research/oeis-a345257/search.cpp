#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

using Rule = std::vector<int>;
int bit(int x, int i) { return (x >> i) & 1; }

// Scores are measured in twentieths. Action d means to examine a fresh block.
int cell(int d, int x, int y, int a, int b) {
    if (a == d && b == d) return 7;
    if (a == d) return 10 * bit(y, b);
    if (b == d) return 10 * bit(x, a);
    return 20 * bit(x, a) * bit(y, b);
}

int response(int d, const Rule& opponent, Rule& reply,
             std::mt19937& rng, std::uint64_t* ways = nullptr) {
    int m = 1 << d, total = 0;
    std::uint64_t count = 1;
    for (int x = 0; x < m; ++x) {
        std::vector<int> scores(d + 1);
        for (int y = 0; y < m; ++y) {
            int a = opponent[y];
            if (a < d && !bit(x, a)) continue;
            for (int b = 0; b <= d; ++b) scores[b] += cell(d, x, y, a, b);
        }
        int best = *std::max_element(scores.begin(), scores.end());
        int ties = 0;
        for (int b = 0; b <= d; ++b) if (scores[b] == best) {
            ++ties;
            if (rng() % ties == 0) reply[x] = b;
        }
        count *= ties;
        total += best;
    }
    if (ways) *ways = count;
    return total;
}

int main(int argc, char** argv) {
    int d = argc > 1 ? std::atoi(argv[1]) : 3;
    int trials = argc > 2 ? std::atoi(argv[2]) : 100;
    std::mt19937 rng(1703 + d);
    int m = 1 << d;
    Rule a(m), b(m);
    if (d <= 3) {
        int best = -1, rules = 0, maximizing = 0;
        std::uint64_t pairs = 0;
        for (;;) {
            std::uint64_t ways;
            int value = response(d, a, b, rng, &ways);
            ++rules;
            if (value > best) { best = value; maximizing = 0; pairs = 0; }
            if (value == best) { ++maximizing; pairs += ways; }
            int i = 0;
            while (i < m && ++a[i] > d) a[i++] = 0;
            if (i == m) break;
        }
        std::cout << "width " << d << " rules " << rules << " best " << best
                  << "/" << 20*m*m << " maximizing first rules " << maximizing
                  << " maximizing pairs " << pairs << "\n";
        return 0;
    }
    int best = -1;
    Rule seed(m);
    const int triple[8] = {-1,1,0,0,2,1,2,-1};
    for (int y = 0; y < m; ++y) {
        seed[y] = d;
        for (int pos = 0; pos+3 <= d; pos += 3) {
            int action = triple[(y >> pos) & 7];
            if (action >= 0) { seed[y] = pos+action; break; }
        }
    }
    for (int trial = 0; trial < trials; ++trial) {
        a = seed;
        int noise = trial == 0 ? 0 : rng() % 100;
        for (int& x : a) if (int(rng() % 100) < noise) x = rng() % (d+1);
        int flat = 0, prev = -1;
        for (int t = 0; t < 45 && flat < 6; ++t) {
            int v = response(d, a, b, rng);
            if (v > best) best = v;
            if (v > 7*m*m) {
                std::cout << "STRICT improvement at width " << d << "\n";
                for (const auto& r : {a,b}) { for (int z : r) std::cout << z << " "; std::cout << "\n"; }
                return 2;
            }
            flat = v == prev ? flat+1 : 0;
            prev = v;
            a.swap(b);
        }
    }
    std::cout << "width " << d << " trials " << trials << " best " << best << "/" << 20*m*m << "\n";
}

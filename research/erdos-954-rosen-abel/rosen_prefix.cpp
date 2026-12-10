// Segment the integer line so only one block of pair multiplicities is needed.
// Output the increasing list of Rosen terms through the given bound.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    using integer = std::int64_t;
    const integer limit = std::stoll(argv[1]);
    if (limit < 1 || limit > (integer{1} << 36)) return 1;
    const integer width = 1 << 20;
    std::vector<integer> terms{0};
    integer count = 0;
    for (integer lo = 1; lo <= limit; lo += width) {
        const integer hi = std::min(limit, lo + width - 1);
        std::vector<integer> hits(hi - lo + 1);
        // Pairs of old positive terms, with the larger term fixing the row.
        for (auto j = terms.begin() + 1; j < terms.end(); ++j) {
            auto start = std::lower_bound(terms.begin() + 1, j + 1, lo - *j);
            auto stop = std::upper_bound(start, j + 1, hi - *j);
            for (auto i = start; i != stop; ++i) ++hits[*i + *j - lo];
        }
        for (integer n = lo; n <= hi; ++n) {
            count += hits[n - lo];
            if (count >= n) continue;
            if (count != n - 1) return 2;
            terms.push_back(n);
            ++count; // The pair (0,n).
            for (auto i = terms.begin() + 1; i < terms.end() && *i <= hi - n; ++i)
                ++hits[*i + n - lo];
        }
    }
    for (auto a : terms) std::cout << a << '\n';
}

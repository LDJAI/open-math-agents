#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
// At a terminal 3-step with incoming r = 1 or 3 and a preceding 1,
// a suffix of L consecutive (1,3) pairs certifies respectively the
// 4j+1,4j+2 or the 4j+3,4j+4 entries for 0 <= j < L.
int main() {
    const int N = 100000000;
    std::vector<bool> seen(9*N+1);
    seen[0] = true;
    int64_t x = 0;
    int len = 0, prev = 0, prevprev = 0, high[2] = {};
    int last = -1, repeat = 0, longest = 0;
    for (int n=1; n<=N; ++n) {
        int r = x%n;
        int q = 0;
        x = r;
        while (x < int64_t(seen.size()) && seen[x]) { x+=n; ++q; }
        if (x >= int64_t(seen.size())) seen.resize(x+1000);
        seen[x] = true;
        if (q == 3 && prev == 1) {
            len = prevprev == 3 ? len+1 : 1;
            if (r == 1 || r == 3) {
                int phase = r/2;
                high[phase] = std::max(high[phase],len);
                for (int j=0; j<len; ++j)
                    assert(seen[r+4*j] && seen[r+4*j+1]);
                repeat = last == r ? repeat+1 : 1;
                last = r;
                longest = std::max(longest,repeat);
                printf("index %d, r %d, pairs %d, certified through %d\n",n,r,len,4*std::min(high[0],high[1]));
            }
        } else if (q != 1 || prev != 3) len=0;
        prevprev=prev;
        prev=q;
        if (q>r) { len=0; prev=0; }
    }
    printf("through %d, maxima %d and %d, longest consecutive equal phases among detections %d\n",N,high[0],high[1],longest);
}

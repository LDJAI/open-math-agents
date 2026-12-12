// g++ -O3 -std=c++17 search.cpp -lgmpxx -lgmp -o search
// ./search 6502 7000 100000000 6704
// The last parameter caps Fermat tests. Higher survivors stay unresolved.
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
mpz_class power(unsigned x, unsigned n) {
    mpz_class z;
    mpz_ui_pow_ui(z.get_mpz_t(), x, n);
    return z;
}
int main(int argc, char **argv) {
    if (argc != 5) return 1;
    int lo = atoi(argv[1]), hi = atoi(argv[2]), bound = atoi(argv[3]), cap = atoi(argv[4]);
    if (lo < 2 || hi > 7000 || lo > hi || lo%2 || bound < 1000000 || bound > 100000000) return 2;
    mpz_class small, big;
    mpz_primorial_ui(small.get_mpz_t(), 1000000);
    mpz_primorial_ui(big.get_mpz_t(), bound);
    for (int m = lo; m <= hi; m += 2) {
        int k = 2*m + 1;
        mpz_class a = power(m, k), b = power(k, m);
        mpz_class v = (a << k) + a*b + b*b, d;
        mpz_gcd(d.get_mpz_t(), small.get_mpz_t(), v.get_mpz_t());
        if (d == 1) mpz_gcd(d.get_mpz_t(), big.get_mpz_t(), v.get_mpz_t());
        if (d > 1 && d < v) {
            gmp_printf("%d gcd %Zd\n", m, d.get_mpz_t());
        } else if (m <= cap) {
            mpz_class base = 2, e = v-1, r;
            mpz_powm(r.get_mpz_t(), base.get_mpz_t(), e.get_mpz_t(), v.get_mpz_t());
            printf("%d %s\n", m, r == 1 ? "unresolved" : "Fermat");
        } else printf("%d unresolved\n", m);
        fflush(stdout);
    }
}

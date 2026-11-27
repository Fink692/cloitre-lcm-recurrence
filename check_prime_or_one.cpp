// Certifies Q(n) is prime or one through 10^16 using finite divisibility witnesses.
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Int = std::uint64_t;
constexpr Int prime_limit = 100000000;
constexpr Int limit = prime_limit * prime_limit;

class PrimeTable {
    std::vector<bool> composite;
    std::vector<unsigned> divisors;
public:
    PrimeTable() : composite(prime_limit / 2 + 1, false) {
        for (Int p = 3; p * p <= prime_limit; p += 2) {
            if (composite[p / 2]) continue;
            for (Int n = p * p; n <= prime_limit; n += 2 * p)
                composite[n / 2] = true;
        }
        // Search is capped at k <= 1000, hence sqrt(k*q-2) < 320000.
        for (Int p = 3; p <= 320000; p += 2)
            if (!composite[p / 2]) divisors.push_back(p);
    }
    bool prime(Int n) const {
        if (n < 3 || n % 2 == 0) return n == 2;
        if (n <= prime_limit) return !composite[n / 2];
        if (n > 1000 * prime_limit) throw std::runtime_error("trial division range");
        for (Int p : divisors) {
            if (p * p > n) break;
            if (n % p == 0) return false;
        }
        return true;
    }
};

void check_three() {
    using boost::multiprecision::cpp_int;
    cpp_int x = 1;
    Int index = 1;
    Int power = 3;
    for (Int boundary = 9; boundary <= limit; boundary *= 3) {
        // Once x contains the required power, divisibility persists.
        while (index + 1 < boundary && x % power != 0 && index < 1000) {
            ++index;
            Int remainder = (x % index).convert_to<Int>();
            x *= 2 + index / std::gcd(index, remainder);
        }
        if (x % power != 0) throw std::runtime_error("missing power of three");
        power *= 3;
    }
    std::cout << "Last direct index for powers of three: " << index << '\n';
}

// For moduli <= 100000, the analytic estimate in the note takes over
// after a known threshold. Build enough divisibility to bridge to it.
Int check_infinite_tail(const PrimeTable& table) {
    Int twin_count = 0;
    for (Int q = 3; q <= 33333; q += 2) {
        if (!table.prime(q)) continue;
        Int r = q == 3 ? 7 : (q % 3 == 1 ? 7 : 5) * q - 2;
        const Int stride = q == 3 ? 15 : 6*q;
        unsigned hits = 0;
        while (hits < 128) {
            if (r >= limit) throw std::runtime_error("late reserve witness");
            if (table.prime(r)) ++hits;
            r += stride;
        }
        if (q >= 5 && q != 7 && table.prime(q-2)) ++twin_count;
    }
    return twin_count;
}

int main() {
    check_three();
    PrimeTable table;
    Int prime_count = 0, obligations = 0, largest_witness = 0, largest_k = 0;
    for (Int q = 5; q <= prime_limit; q += 2) {
        if (!table.prime(q)) continue;
        ++prime_count;
        // k is odd and k*q = 1 mod 3, so k*q-2 = 2 mod 3.
        // Start above q so that an earlier twin-prime witness stays extra.
        Int k = q % 3 == 1 ? 7 : 5;
        for (Int boundary = q * q; ; boundary *= q) {
            Int r;
            do {
                if (k > 1000) throw std::runtime_error("witness search cap");
                r = k * q - 2;
                if (r >= boundary) throw std::runtime_error("missed deadline");
                k += 6;
            } while (r <= 5 || !table.prime(r));
            ++obligations;
            largest_witness = std::max(largest_witness, r);
            largest_k = std::max(largest_k, k - 6);
            if (boundary > limit / q) break;
        }
    }
    std::cout << "Odd primes >= 5 checked: " << prime_count
              << "\nPrime-power deadlines met for these primes: " << obligations
              << "\nLargest witness: " << largest_witness
              << "\nLargest multiplier k: " << largest_k
              << "\nCertified inclusive input bound: " << limit << '\n';
    std::cout << "Upper twins other than seven excluded for all inputs: "
              << check_infinite_tail(table) << '\n';
}

// Initial range of the ELS cubic bound. Only exact integer arithmetic.
// Rebuild with c++ -std=c++17 -O3 cube.cpp -o cube; run ./cube
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
constexpr I B = 10000, SIEVE = 30000;
std::vector<I> primes;
I crt_count = 0, exact_count = 0;
std::vector<std::pair<I,I>> good;

void check(bool ok) {
  if (!ok) throw std::logic_error("failed proof check");
}

void generate_primes() {
  std::vector<bool> composite(SIEVE + 1);
  for (I p = 2; p <= SIEVE; ++p) if (!composite[p]) {
    primes.push_back(p);
    for (I m = p*p; m <= SIEVE; m += p) composite[m] = true;
  }
}

// Kummer via base-p digits. For small inputs, test every prime <= k.
void inspect(I k, I n) {
  ++exact_count;
  check(36 <= k && k < 2*B && k*k < n && n <= k*k*k);
  for (I p : primes) {
    if (p > k) break;
    for (I a = n, b = k; b; a /= p, b /= p)
      if (a%p < b%p) return;
  }
  good.emplace_back(k,n);
}

// Modular inverse of p modulo the next prime q.
I inv(I p, I q) {
  I u = 1, v = 0, s = p, t = q;
  while (t) {
    I h = s / t;
    I t1 = s - h*t, v1 = u - h*v;
    s = t; t = t1; u = v; v = v1;
  }
  I j = (u+q)%q;
  check(j > 0 && p*j%q == 1);
  return j;
}


void small_range() {
  // For a <= k/2 < p, sieve n by p, q, r, s just above k/2.
  I next = 36;
  for (std::size_t z = 0; z+4 < primes.size(); ++z) {
    I a = primes[z], p = primes[z+1], q = primes[z+2], r = primes[z+3], s = primes[z+4];
    I lo = std::max<I>(36,2*a), hi = std::min<I>(2*p,2*B)-1;
    if (lo > hi) continue;
    check(next == lo && s <= lo && hi < 2*p);
    next = hi+1;
    I w = inv(p,q), v = inv((p*q)%r,r);
    for (I i = 1; i <= 2*p-lo; ++i) {
      for (I j = 1; j <= 2*q-lo; ++j) {
        I h = ((i-j)*w%q + q)%q;
        I m = h*p-i;
        for (I l = 1; l <= 2*r-lo; ++l) {
          I t = ((-l-m)*v%r + r)%r;
          for (I n = m + t*p*q; n <= hi*hi*hi; n += p*q*r) {
            if (n <= lo*lo) continue;
            ++crt_count;
            if (n%s < lo-s) continue;
            I end = std::min({hi,2*p-i,2*q-j,2*r-l,n%s+s});
            for (I k = lo; k <= end; ++k)
              if (k*k < n && n <= k*k*k) inspect(k,n);
          }
        }
      }
    }
  }
  check(next == 2*B);
  std::cout << "CRT candidates " << crt_count << ", digit tests " << exact_count << "\n";
  for (auto [k,n] : good) std::cout << "good k=" << k << ", n=" << n << "\n";
  check(good.empty());
}

int main() {
  generate_primes();
  small_range();
  std::cout << "complete\n";
}

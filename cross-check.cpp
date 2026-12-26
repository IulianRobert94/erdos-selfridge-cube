// Independent check, one column at a time. Enumerate the least nonnegative
// solutions of the three congruences using complete tables of modular steps.
// C++17, with no external library or data file.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
std::vector<I> primes;
I candidates = 0, upper_survivors = 0, exceptions239 = 0;

void require(bool ok) {
  if (!ok) throw std::logic_error("failed independent check");
}

bool prime(I n) {
  for (I j = 2; j*j <= n; ++j) if (n%j == 0) return false;
  return n > 1;
}

// entry a is the least z >= 0 such that step*z == a (mod modulus).
std::vector<I> steps(I step, I modulus) {
  std::vector<I> lookup(modulus, -1);
  I residue = 0;
  for (I z = 0; z < modulus; ++z) {
    require(lookup[residue] == -1);
    lookup[residue] = z;
    residue = (residue + step)%modulus;
  }
  for (I a = 0; a < modulus; ++a)
    require(lookup[a] >= 0 && step*lookup[a]%modulus == a);
  return lookup;
}

// Legendre's formula, used when the upper-half test alone is inconclusive.
bool has_small_prime(I n, I k) {
  for (I p : primes) {
    if (p > k) break;
    I v = 0;
    for (I power = p; power <= n; power *= p)
      v += n/power - k/power - (n-k)/power;
    if (v > 0) return true;
  }
  return false;
}

void column(I k) {
  std::vector<I> upper;
  for (I p : primes)
    if (2*p > k && p <= k) upper.push_back(p);
  require(upper.size() >= 3);
  const I p = upper[0], q = upper[1], r = upper[2];
  const I period = p*q*r;
  const auto table_q = steps(p,q);
  const auto table_r = steps(p*q,r);
  for (I a = k-p; a < p; ++a) {
    for (I b = k-q; b < q; ++b) {
      I base = a + p*table_q[(b+q-a)%q];
      require(0 <= base && base < p*q);
      I off = r - base%r;
      for (I c = k-r; c < r; ++c) {
        I start = base + p*q*table_r[(c+off)%r];
        for (I n = start; n <= k*k*k; n += period) {
          if (n < 2*k) continue;
          ++candidates;
          std::size_t z = 3;
          while (z < upper.size() && n%upper[z] + upper[z] >= k) ++z;
          if (z < upper.size()) continue;
          ++upper_survivors;
          require(k < 287 && has_small_prime(n,k));
          if (k >= 239) {
            require(n > k*k);
            std::cout << "survivor k=" << k << ", n=" << n << "\n";
            ++exceptions239;
          }
        }
      }
    }
  }
}

int main() {
  for (I p = 2; p < 20000; ++p) if (prime(p)) primes.push_back(p);
  require(!has_small_prime(37619,35));
  for (I k = 36; k < 20000; ++k) column(k);
  require(exceptions239 == 169);
  std::cout << "individual columns 19964, candidates " << candidates
            << ", all upper survivors " << upper_survivors
            << ", survivors from 239 " << exceptions239 << "\ncomplete\n";
}

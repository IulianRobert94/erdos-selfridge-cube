# The cubic conjecture for the Erdős–Selfridge function and the sharp threshold 287

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

Write $g(k)$ for the first row $n>k+1$ for which every prime divisor of $\binom nk$ exceeds $k$.

**For every integer $k>35$ one has $g(k)>k^3$.** This proves the second explicit conjecture of Erdős, Lacampagne and Selfridge [on p. 218, immediately after Corollary 2](https://scispace.com/pdf/estimates-of-the-least-prime-factor-of-a-binomial-4zjk791bsr.pdf#page=4). The column bound is sharp. No prime up to 35 divides $\binom{37619}{35}$.

**For every $k\ge287$ and every $2k\le n\le k^3$**, there is a prime $k/2<p\le k$ with $n\bmod p<k\bmod p$. This first digit alone forces divisibility by $p$. At $(k,n)=(286,15018454)$ none of these primes divides the binomial coefficient, even if higher digits are used.

Read the [seven-page paper](paper/erdos-selfridge-cube.pdf) or its [LaTeX source](paper/erdos-selfridge-cube.tex). The [companion paper](https://github.com/IulianRobert94/erdos-selfridge-square/tree/645c652b78886e48d70aa4163fe5fd069d9ea118) supplies the range through the square. The full estimates asked in [Erdős 1094](https://www.erdosproblems.com/1094) and [1095](https://www.erdosproblems.com/1095) are outside these results.

## An estimate beyond the cube

Let $X=k/2\ge10^{23}$, $L=\log X$ and $H=X/(64L)$. For every integer $4X^2\le n\le X^4/(4\cdot 10^9 L^7)$ **more than $0.14H/L$ primes** in $(X,X+H]$ satisfy the first digit test. For a missed prime the fraction $n/p$ lies just below an integer. A nonnegative trigonometric kernel and finite differences of $n/m$ bound how many integers $m$ in the interval can have this property. There are more primes than possible misses.

[The formal statement](Cubic/Large.lean) is `Cubic.many_carries`. Its only external input is the published [estimate for the Chebyshev function](https://arxiv.org/pdf/2002.11068v2#page=5) with constant $0.0244$. The proof uses no hypothesis on zeta zeros. Lean checks the [first](Cubic/Phase.lean) and [second](Cubic/Curvature.lean) difference estimates, the [kernel](Cubic/Kernel.lean), [reciprocal identities](Cubic/Reciprocal.lean), [scales](Cubic/Scale.lean), [sum bounds](Cubic/Sums.lean), [prime supply](Cubic/Width.lean) and [localization](Cubic/Waves.lean).

## Verification of the exact thresholds

[The final theorems](Cubic/Final.lean) are formal implications. The written proof supplies the remaining inputs as follows.

| Input | Check |
|---|---|
| Square range | The pinned [companion project](https://github.com/IulianRobert94/erdos-selfridge-square/tree/645c652b78886e48d70aa4163fe5fd069d9ea118), including its finite verifications and the complementary-index theorem of Ecklund |
| $10^4\le X\le10^{23}$ | [85,746 quadruples](verify-cube.py) covering 4,385 overlapping blocks. [Lean](Cubic/Rows.lean) proves the implication for any admissible row. The [data](cube-low.txt) and [two](cube-mid.txt) [progression files](cube-progressions.txt) are checked with integer arithmetic. Primality uses [Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864#page=2). |
| Smaller columns above the square | [All primes](cube.cpp) from column 36 and [the upper-half units test](iis-cube.cpp) from column 239. A [separate implementation](cross-check.cpp) works one column at a time and uses Legendre's formula. |
| Sharpness | [Both counterexamples](Cubic/Endpoints.lean) are checked directly in the Lean kernel by iterating Lucas' congruence. |

The cited external theorems, the primality of the table entries and the exhaustive enumerations have not been formalized in this repository. [Cubic.lean](Cubic.lean) prints the hypotheses, conclusions and 26 axiom reports. The [saved output](verification/lean.txt) contains only the three standard Lean axioms.

## Reproduction

Use elan, Python 3.9 or later and a C++17 compiler.

```sh
lake exe cache get
lake build
lake env lean Cubic.lean
python3 -B verify-cube.py
mkdir -p tmp
for name in cube iis-cube cross-check; do
  c++ -std=c++17 -O3 "$name.cpp" -o "tmp/$name"
  "tmp/$name" > "tmp/$name.txt"
  diff -u "verification/$name.txt" "tmp/$name.txt"
done
```

[Integer coverage](verification/cover.txt) · [All primes](verification/cube.txt) · [Upper half](verification/iis-cube.txt) · [Independent check](verification/cross-check.txt)


[GitHub Actions](https://github.com/IulianRobert94/erdos-selfridge-cube/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/erdos-selfridge-cube) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.

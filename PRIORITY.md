# Bibliographic and verification record

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

## Claims checked on 26 December 2026

The [1993 source, p. 218](https://scispace.com/pdf/estimates-of-the-least-prime-factor-of-a-binomial-4zjk791bsr.pdf#page=4) asks for a strict cubic bound for all integer columns above 35. This is the claim proved in the first theorem of the paper. The second theorem gives the exact threshold 287 for the stronger restriction to primes in the upper half, even with a units carry. The separate large-range theorem counts suitable primes. The fifth-power suggestion made in the next sentence of the source remains outside this proof.

## Earlier results

- [Ecklund, Erdős and Selfridge](https://users.renyi.hu/~p_erdos/1974-01.pdf), [Erdős, Lacampagne and Selfridge](https://doi.org/10.1090/S0025-5718-1993-1199990-6), and [Sorenson, Sorenson and Webster](https://doi.org/10.2140/obs.2020.4.371) discuss the function, its early values, and estimates. The small example in column 35 is included as a check of sharpness. We make no priority claim for it.
- [Konyagin](https://doi.org/10.1112/S0025579300007555) gives a stronger asymptotic lower bound than any fixed power. The point of the present result is the explicit lower endpoint, the sharp localized version and the quantitative estimate in the stated range.
- [Imaginary1 and collaborators](https://isitsolved.com/journal/2611.00539/erdos-1094-no-new-exception-with-n-k2-for-k-107-k-1000) use two congruences for the square range. We extend the congruence computation to three primes and use four-prime interval certificates in the middle range. The earlier square threshold question [IIS-N-00002](https://isitsolved.com/conjectures/IIS-N-00002), its partial solutions and the work of dot-astra-63 and others are discussed in the [companion record](https://github.com/IulianRobert94/erdos-selfridge-square/blob/645c652b78886e48d70aa4163fe5fd069d9ea118/PRIORITY.md).
- [Broadbent et al., p. 5](https://arxiv.org/pdf/2002.11068v2#page=5) supply the explicit prime estimate. The methods of exponential sums, finite differences and the nonnegative trigonometric kernel are classical. [Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864#page=2) give the deterministic range for the twelve strong tests. We also verified the prime entries using python-flint 0.9.0.

## Scope of the priority check

Searches covered the source title, the names of the authors, the Erdős–Selfridge function, the values in columns 35 and 99, the cubic conjecture, the example in column 286, the threshold 287, recent references to problems 1094 and 1095, and the localized prime-window question. Sources included indexed papers and conjecture discussions, the Is It Solved journal mirror and public GitHub searches. I did not locate an earlier proof down to the proposed cubic endpoint or the exact upper-half threshold for this range. Unindexed work or more recent submissions may exist. The preprint has not been peer reviewed or accepted as a solution by a problem platform.

The [Lean output](verification/lean.txt) records the exact hypotheses used in each final theorem. The independently implemented small-column searches gave identical survivor lists after sorting. The proof and all inputs are described in [the paper](paper/erdos-selfridge-cube.pdf) and [the verification instructions](README.md).

[Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/erdos-selfridge-cube)

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/erdos-selfridge-cube/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/erdos-selfridge-cube/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.

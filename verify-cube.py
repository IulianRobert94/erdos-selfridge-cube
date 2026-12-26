"""Verify the finite four-prime covering using only Python 3.9+.

Run python3 verify-cube.py for the standalone proof.
Run python3 verify-cube.py --flint for a separate verification with python-flint.
Both modes require the three cube-*.txt data files in this directory.
"""
from itertools import groupby
from math import lcm, prod
from pathlib import Path
import sys


def check(ok):
    if not ok:
        raise ArithmeticError("certificate check failed")


def verify_prime(n):
    # Sorenson--Webster (Math. Comp. 86, 2017, Theorem 1.1).
    check(37 < n < 318665857834031151167461 and n % 2 == 1)
    if use_flint:
        check(fmpz(n).is_prime() == 1)
        return
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        r = pow(a, d, n)
        if r == 1 or r == n-1:
            continue
        for _ in range(s-1):
            r = (r*r) % n
            if r == n-1:
                break
        else:
            raise ArithmeticError(f"composite witness {n}")


def rows(name, step):
    with Path(__file__).with_name(name).open() as t:
        for line in t:
            if step:
                u, p, d = map(int, line.split())
                yield (u, u + step*u//1000), (p, p+d, p+2*d, p+3*d), 0
            else:
                u, v, p, q, r, s, j = map(int, line.split())
                yield (u, v), (p, q, r, s), j


def forbidden(u, v, points, j):
    p, q, r, s = points
    check(u < v < p < q < r < s <= 2*u and j >= 0)
    for t in points:
        verify_prime(t)
    den = [prod(abs(x-y) for y in points if x != y) for x in points]
    c = lcm(*den)
    a, b, d, e = (c//t for t in den)
    check(a+d == b+e)
    total = prod(points)
    check(a*q*r*s - b*p*r*s + d*p*q*s - e*p*q*r == c)
    margin = 2*(s-u)*(a+d)*p*q*r
    lo = (j*total + margin + c-1)//c
    hi = ((j+1)*total - margin)//c
    return lo, hi


def verify(name, step, start, stop):
    blocks = 0
    count = 0
    expected = start
    for (u,v), values in groupby(rows(name, step), lambda row: row[0]):
        check(u == expected)
        intervals = sorted(forbidden(u,v,points,j) for _,points,j in values)
        cursor = 4*u*u
        for lo,hi in intervals:
            check(lo <= cursor)
            cursor = max(cursor, hi+1)
        check(cursor > 8*v**3)
        count += len(intervals)
        expected = v
        blocks += 1
    check(expected >= stop)
    print(f"{name}: {blocks} blocks, {count} quadruples, {start} through {expected}")


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--flint"]))
    use_flint = bool(sys.argv[1:])
    if use_flint:
        from flint import fmpz
    verify("cube-low.txt", 0, 10**4, 2*10**6)
    verify("cube-mid.txt", 5, 2*10**6, 10**9)
    verify("cube-progressions.txt", 18, 10**9, 10**23)
    print("complete")

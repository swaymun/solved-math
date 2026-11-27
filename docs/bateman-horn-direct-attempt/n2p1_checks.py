"""Numerical checks for n^2+1 (ATTEMPT.md, section 8).
Run: python3 -I n2p1_checks.py [Y]
  - full factorisation of n^2+1, n<=Y, by sieving with roots of -1 mod p
  - sum Lambda(n^2+1) against C*Y,   C = prod_p (1-rho(p)/p)/(1-1/p)
  - type-I partial sums  T(D) = -sum_n sum_{d | n^2+1, d<=D} mu(d) log d
  - parity witnesses sum mu(n^2+1), sum lambda(n^2+1)
"""
import sys, math
import numpy as np

Y = int(sys.argv[1]) if len(sys.argv) > 1 else 300_000

# primes up to Y
sv = np.ones(Y + 1, dtype=bool)
sv[:2] = False
for p in range(2, int(Y**0.5) + 1):
    if sv[p]:
        sv[p * p::p] = False
primes = np.nonzero(sv)[0]

n = np.arange(0, Y + 1, dtype=np.int64)
val = n * n + 1
rem = val.copy()
Om = np.zeros(Y + 1, dtype=np.int64)
sqfree = np.ones(Y + 1, dtype=bool)
# small-prime-part bookkeeping for divisor sums: store list of (prime) per n lazily
fac = [[] for _ in range(Y + 1)]

def sqrt_m1(p):
    g = 2
    while pow(g, (p - 1) // 2, p) != p - 1:
        g += 1
    return pow(g, (p - 1) // 4, p)

C = 1.0
for p in primes:
    p = int(p)
    if p == 2:
        roots = [1]
    elif p % 4 == 1:
        r = sqrt_m1(p)
        roots = [r, p - r]
    else:
        roots = []
    C *= (1 - len(roots) / p) / (1 - 1 / p)
    for r in roots:
        idx = np.arange(r, Y + 1, p)
        if idx.size == 0:
            continue
        first = True
        while idx.size:
            rem[idx] //= p
            Om[idx] += 1
            if first:
                for i in idx.tolist():
                    fac[i].append(p)
                first = False
            else:
                sqfree[idx] = False
            idx = idx[rem[idx] % p == 0]
# leftover cofactor is 1 or a prime > Y  (n^2+1 < (Y+1)^2, at most one prime factor > Y)
big = rem > 1
Om[big] += 1
print(f"Y={Y}  C(partial product to Y)={C:.6f}   (true 1.3728134...)")

isP = (Om == 1) & (n >= 1)
psi = float(np.sum(np.log(val[isP].astype(np.float64))))
print(f"sum_{{n<=Y}} Lambda(n^2+1) [primes only] = {psi:.1f};  2*C*Y... note Lambda=log(n^2+1)~2 log n")
# Bateman-Horn: #{n<=Y: n^2+1 prime} ~ (C/2) Y/log Y ; sum log(n^2+1) over those ~ C*Y
print(f"   C*Y = {C*Y:.1f}   ratio = {psi/(C*Y):.5f}   count={int(isP.sum())}  (C/2)*Li-type={C/2*sum(1/math.log(t) for t in range(2,Y+1)):.1f}")

lam = np.where(Om % 2 == 0, 1, -1)
mu = np.where(sqfree, lam, 0)
print(f"sum_{{n<=Y}} lambda(n^2+1) = {int(lam[1:].sum())},  sum mu(n^2+1) = {int(mu[1:].sum())},  sqrt(Y)={Y**0.5:.0f}")

# type-I partial sums: for each n enumerate squarefree divisors d of n^2+1 built from primes<=Y and the big prime
marks = [Y ** e for e in (0.5, 0.67, 0.8, 0.9, 1.0, 1.1, 1.25, 1.5, 1.75, 2.01)]
T = np.zeros(len(marks))
for i in range(1, Y + 1):
    ps = fac[i][:]
    if rem[i] > 1:
        ps.append(int(rem[i]))
    divs = [(1, 1)]
    for p in ps:
        divs += [(d * p, -s) for d, s in divs]
    for d, s in divs:
        if d == 1:
            continue
        c = -s * math.log(d)
        for j, D in enumerate(marks):
            if d <= D:
                T[j] += c
print("type-I partial sums T(D) = -sum_n sum_{d|n^2+1, d<=D} mu(d) log d ; (T(D) - C*Y)/Y")
for D, t in zip(marks, T):
    print(f"   D=Y^{math.log(D)/math.log(Y):.2f}  T={t:12.1f}  (T-CY)/Y={(t-C*Y)/Y:+.5f}")
print(f"   check: T(Y^2) should equal sum_n Lambda(n^2+1) incl. prime powers; primes-only sum = {psi:.1f}")

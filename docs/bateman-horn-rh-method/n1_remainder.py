"""Sanity check of the quantity the GRH proof bounds one-sidedly.

R_q(x) = sum_{n<=x, n=1 mod q} Lambda(n) (1 - (n/d)) (1/n - 1/x) - log x / phi(q) - c_q
(New/Reduction/Zeros/PrimeError.lean, `primeRemainder`), for q0 = 18480 and the least prime
d = q0/2 - 1 mod q0.  c_q is not computed from L'/L here; we check the c-free statement
    D(x, X) = [S(x) - log x/phi] - [S(X) - log X/phi]  with  S(y) = sum lambda(n)(1/n - 1/y)
which equals R(x) - R(X), and look at sqrt(x) * D(x, X) for X = top of range.
Run: python3 -I n1_remainder.py
"""
import math

Q0 = 18480
PHI = 3840  # phi(16)*phi(3)*phi(5)*phi(7)*phi(11) = 8*2*4*6*10


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):  # deterministic below 3.4e14
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(n, d):
    r = pow(n % d, (d - 1) // 2, d)
    return -1 if r == d - 1 else r


def main():
    d = Q0 // 2 - 1
    while not is_prime(d):
        d += Q0
    assert d % 8 == 7
    print("q0 =", Q0, "phi =", PHI, "d =", d)
    XMAX = 4 * 10**10
    # prime powers n = p^k = 1 mod q0, n <= XMAX, with weight log p * (1 - (n/d))
    terms = []
    n = 1 + Q0
    while n <= XMAX:
        if is_prime(n):
            w = math.log(n) * (1 - legendre(n, d))
            if w:
                terms.append((n, w))
        n += Q0
    # proper prime powers p^k, k>=2 (few): brute force over p <= sqrt(XMAX)
    lim = int(math.isqrt(XMAX))
    sieve = bytearray([1]) * (lim + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(lim**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    npow = 0
    for p in range(2, lim + 1):
        if sieve[p]:
            pk = p * p
            while pk <= XMAX:
                if pk % Q0 == 1:
                    w = math.log(p) * (1 - legendre(pk, d))
                    if w:
                        terms.append((pk, w))
                        npow += 1
                pk *= p
    terms.sort()
    print("terms with nonzero weight:", len(terms), "(proper prime powers:", npow, ")")

    def S(y):
        return sum(w * (1.0 / n - 1.0 / y) for n, w in terms if n <= y)

    top = S(XMAX) - math.log(XMAX) / PHI
    print("%12s %14s %14s" % ("x", "R(x)-R(X)", "sqrt(x)*diff"))
    for e in (5, 6, 7, 8, 9, 10):
        for mant in (1, 3):
            x = mant * 10**e
            if x >= XMAX:
                continue
            diff = S(x) - math.log(x) / PHI - top
            print("%12.3g %14.3e %14.4f" % (x, diff, math.sqrt(x) * diff))


main()

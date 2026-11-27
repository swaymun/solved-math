"""n^2+1 primes as a fixed-trace (Lang-Trotter) condition, and the p-curvature identity.

(1) For a prime p = 4k+1 write p = a^2+b^2, a odd.  Gauss: C(2k,k) = +-2a (mod p).  Hence
        p = n^2+1  <=>  a = +-1  <=>  C(2k,k)^2 = 4 (mod p)  <=>  a_p(E) = +-2,  E: y^2 = x^3 - x.
(2) On the formal group of E (lemniscate model, omega = dt/sqrt(1-t^4)), the invariant derivation
    D = sqrt(1-t^4) d/dt satisfies  D^p = A_p D  (mod p),  A_p = coefficient of t^(p-1) in
    (1-t^4)^(-1/2)  (Hasse invariant; = +-a_p mod p; = 0 iff p = 3 mod 4, the inert/supersingular
    case used by the GRH proof).  We verify D^p(t) = A_p * D(t) as truncated power series mod p.
Run: python3 -I n3_unit_root.py
"""
import math

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

# (1)
bad = cnt = hits = 0
for p in range(5, 60000, 4):
    if not is_prime(p): continue
    k = (p - 1) // 4
    c = 1
    for j in range(1, k + 1):
        c = c * (k + j) % p * pow(j, -1, p) % p
    lhs = (c * c - 4) % p == 0
    r = math.isqrt(p - 1)
    rhs = r * r == p - 1
    cnt += 1; hits += rhs; bad += lhs != rhs
print("(1) primes p=1 mod 4 below 60000:", cnt, "| of the form n^2+1:", hits, "| mismatches:", bad)

# (2)
def binom_series(alpha_num, alpha_den, p, order):
    """coefficients mod p of (1 - t^4)^(alpha), alpha = alpha_num/alpha_den, up to t^order."""
    out = [0] * (order + 1)
    c = 1
    k = 0
    while 4 * k <= order:
        out[4 * k] = c % p
        # c_{k+1} = c_k * (alpha - k)/(k+1) * (-1)
        num = (alpha_num - k * alpha_den) % p
        den = (alpha_den * (k + 1)) % p
        if den == 0:
            assert 4 * (k + 1) > order, "truncate below the first p in a denominator"
            break
        c = c * num % p * pow(den, -1, p) % p * (p - 1) % p
        k += 1
    return out

def mul(f, g, p, order):
    h = [0] * (order + 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                if i + j > order: break
                if b: h[i + j] = (h[i + j] + a * b) % p
    return h

print("(2)   p  A_p  D^p = A_p*D mod p ?   note")
for p in (3, 5, 7, 11, 13, 17, 19, 29, 37, 41):
    M = 12
    order = min(M + p + 2, 4 * p - 1)      # stay below the first denominator divisible by p
    s = binom_series(1, 2, p, order)       # sqrt(1 - t^4)
    w = binom_series(-1, 2, p, order)      # 1/sqrt(1 - t^4)
    A = w[p - 1] if p - 1 <= order else 0
    f = [0, 1] + [0] * (order - 1)
    for _ in range(p):
        df = [(i + 1) * f[i + 1] % p for i in range(order)] + [0]
        f = mul(s, df, p, order)
    valid = order - p                       # each D loses one order of precision
    target = [A * x % p for x in s]
    ok = f[: valid + 1] == target[: valid + 1]
    r = math.isqrt(p - 1)
    note = "inert (supersingular): D^p = 0" if p % 4 == 3 else (
        "p = n^2+1: A_p = +-2" if r * r == p - 1 else "split, |a_p| > 2")
    Ar = A if A <= p // 2 else A - p
    print("    %3d %4d   %s (checked to t^%d)   %s" % (p, Ar, ok, valid, note))

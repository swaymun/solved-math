"""Two further checks (ATTEMPT.md sections 1 and 5).
Run: python3 -I flat_checks.py [N]
 (F) flatness of |S_flat(alpha)|^2 on the circle, S_flat = sum (Lam-Lam_Q)(n) e(n alpha):
     distribution of |S_flat|^2 / mean, and its Fourier coefficient at frequency 2.
 (C) for prime q: variance V(q)=sum_a E(N;q,a)^2 and lag-2 covariance
     C2(q)=sum_a E(N;q,a)E(N;q,a+2), E = psi(N;q,a) - N/phi(q) on reduced classes.
"""
import sys, math
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
M = N + 10
sv = np.ones(M + 1, dtype=bool); sv[:2] = False
for p in range(2, int(M**0.5) + 1):
    if sv[p]:
        sv[p * p::p] = False
primes = np.nonzero(sv)[0]
Lam = np.zeros(M + 1)
Lam[primes] = np.log(primes)
for p in primes[primes <= int(M**0.5) + 1]:
    q = int(p) * int(p)
    while q <= M:
        Lam[q] = math.log(p); q *= int(p)

mu = np.ones(M + 1, dtype=np.int64)
phi = np.arange(M + 1, dtype=np.float64)
for p in primes:
    mu[p::p] *= -1
    phi[p::p] *= (1 - 1.0 / p)
for p in primes[primes <= int(M**0.5) + 1]:
    mu[int(p) * int(p)::int(p) * int(p)] = 0

def LamQ(Q):
    w = np.where(mu[:Q + 1] != 0, 1.0 / np.maximum(phi[:Q + 1], 1), 0.0); w[0] = 0
    out = np.zeros(M + 1)
    for d in range(1, Q + 1):
        if mu[d]:
            out[d::d] += d * mu[d] * w[d::d].sum()
    return out

print(f"N={N}")
print("(F) flatness of |S_flat|^2 (grid = 2^k >= 2N points)")
K = 1 << (int(math.log2(2 * N)) + 1)
for Q in (30, 300):
    fl = (Lam - LamQ(Q))[:N + 1].copy(); fl[0] = 0
    F = np.fft.rfft(fl, K)
    P = np.abs(F) ** 2
    mean = P.mean()
    qs = np.quantile(P / mean, [0.5, 0.9, 0.99, 0.999])
    # second Fourier coefficient of the density = autocorrelation at lag 2
    ac = np.fft.irfft(P, K)
    print(f"  Q={Q}: mean|S|^2/(N logN)={mean/(N*math.log(N)):.4f}  max/mean={P.max()/mean:.1f} "
          f"quantiles(50,90,99,99.9%)={np.round(qs,2)}  [exp(1) law: 0.69 2.30 4.61 6.91]")
    print(f"        lag-2 coefficient / lag-0 = {ac[2]/ac[0]:+.5f}   (needed: o(1/log N); 1/log N={1/math.log(N):.4f})")
    big = P > 20 * mean
    print(f"        share of L2 mass where |S|^2 > 20*mean: {P[big].sum()/P.sum():.4f}")

print("(C) prime q: V(q)/(N log N), C2(q)/(N log N), predicted C2 from HL-on-average /(N log N)")
for q in (101, 1009, 10007, 100003, 500009):
    psi = np.bincount(np.arange(1, N + 1) % q, weights=Lam[1:N + 1], minlength=q)
    E = psi[1:] - N / (q - 1)          # classes 1..q-1
    V = float(np.dot(E, E))
    # lag 2 on reduced classes a and a+2 (skip a = q-2 -> class 0)
    a = np.arange(1, q)
    b = (a + 2) % q
    ok = b != 0
    C2 = float(np.dot(E[a[ok] - 1], E[b[ok] - 1]))
    print(f"  q={q:7d}  V={V/(N*math.log(N)):8.4f}  C2={C2/(N*math.log(N)):+8.4f}   N/q={N/q:9.1f}")

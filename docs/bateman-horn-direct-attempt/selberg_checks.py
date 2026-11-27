"""Checks for the shift-average identity (ATTEMPT.md section 4) and the macroscopic
discrepancy reformulation (section 6).
Run: python3 -I selberg_checks.py [N]
 (V) identity: 2*sum_{0<h<H}(H-h)(psi_2(N;h)-S(h)N) = V(N,H) - H N (log(N/H) - gamma - log 2pi) + small
 (SS) 2*sum_{0<h<H}(H-h) S(h) = H^2 - H log H + (1-gamma-log 2pi) H + O(H^{1/2+eps})
 (D) sup_theta | nu([0,theta]) - theta*nu(T) | / N for nu = |S_flat|^2 d alpha
"""
import sys, math
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
Hmax = 400
M = N + 2 * Hmax + 10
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

C2 = 1.0
for p in primes[1:]:
    C2 *= 1 - 1.0 / (p - 1) ** 2
S2 = 2 * C2
G = 0.5772156649015329

def sing(h):
    if h % 2:
        return 0.0
    s, m = S2, h
    while m % 2 == 0:
        m //= 2
    p = 3
    while p * p <= m:
        if m % p == 0:
            s *= (p - 1) / (p - 2)
            while m % p == 0:
                m //= p
        p += 2
    if m > 1:
        s *= (m - 1) / (m - 2)
    return s

psi = np.concatenate([[0.0], np.cumsum(Lam[1:])])     # psi[k] = psi(k)
print(f"N={N}")
print("(SS) H, 2*sum(H-h)S(h), H^2 - H log H + (1-gamma-log 2pi)H, difference")
for H in (50, 100, 200, 400, 2000, 20000):
    lhs = 2 * sum((H - h) * sing(h) for h in range(1, H))
    rhs = H * H - H * math.log(H) + (1 - G - math.log(2 * math.pi)) * H
    print(f"  H={H:6d}  {lhs:16.2f}  {rhs:16.2f}  diff={lhs-rhs:+9.2f}   H^0.5={H**0.5:.1f}")

print("(V) H, LHS=2*sum(H-h)(psi_2-S N), RHS=V-HN(log(N/H)-gamma-log 2pi), (LHS-RHS)/(H N), V/(H N), Selberg scale log^2 N")
for H in (10, 30, 100, 400):
    lhs = 0.0
    for h in range(1, H):
        lhs += 2 * (H - h) * (float(np.dot(Lam[1:N + 1], Lam[1 + h:N + 1 + h])) - sing(h) * N)
    y = np.arange(0, N)                                 # integer y in [0,N): integrand is constant on [y,y+1)
    V = float(np.sum((psi[y + H] - psi[y] - H) ** 2))
    rhs = V - H * N * (math.log(N / H) - G - math.log(2 * math.pi))
    # exact bookkeeping of the three lower-order terms named in Prop S:
    e2 = float(np.dot(Lam[1:N + 1], Lam[1:N + 1])) - (N * math.log(N) - N)       # sum Lam^2 error
    dH = 2 * sum((H - h) * sing(h) for h in range(1, H)) - (H * H - H * math.log(H) + (1 - G - math.log(2 * math.pi)) * H)
    I = float(np.sum(psi[y + H] - psi[y]))                                        # int_0^N (psi(y+H)-psi(y)) dy
    corr = H * e2 + N * dH - 2 * H * (I - H * N)
    print(f"  H={H:4d}  LHS={lhs:14.1f}  RHS={rhs:14.1f}  rel.diff={(lhs-rhs)/(H*N):+.5f}  V/(HN)={V/(H*N):.4f}"
          f"  pred={math.log(N/H)-G-math.log(2*math.pi):.4f}  log^2N={math.log(N)**2:.1f}")
    print(f"          after exact lower-order terms: (RHS - LHS - corr)/(H N) = {(rhs-lhs-corr)/(H*N):+.2e}"
          f"   [psi(N)-N={psi[N]-N:+.1f}, e2={e2:+.1f}, delta_H={dH:+.2f}]")

# (D) macroscopic discrepancy of the spectral measure of Lam_flat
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

print("(D) Q, nu(T)/N, sup_theta |nu([0,theta]) - theta nu(T)| / N   (theta in [0,1/2], density is even)")
K = 1 << (int(math.log2(2 * N)) + 1)
for Q in (30, 300, 1000):
    fl = (Lam - LamQ(Q))[:N + 1].copy(); fl[0] = 0
    P = np.abs(np.fft.rfft(fl, K)) ** 2 / K            # density samples * (1/K) spacing
    P[0] *= 0.5                                         # half-cell at 0
    cum = np.cumsum(P)
    tot2 = 2 * cum[-1]                                  # full-circle mass (approx)
    theta = np.arange(len(P)) / K
    disc = cum - theta * tot2
    j = int(np.argmax(np.abs(disc)))
    print(f"  Q={Q:5d}  nu(T)/N={tot2/N:.4f}  sup|disc|/N={abs(disc[j])/N:.5f} at theta={theta[j]:.4f}")

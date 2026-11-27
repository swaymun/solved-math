"""Numerical sanity checks for the twin-prime reductions in ATTEMPT.md.
Run: python3 -I twin_checks.py [N]
Checks:
  (A)  psi_2(N) - S*N  vs  B_Q(N) = sum Lam_flat(n) Lam_flat(n+2), Lam_flat = Lam - Lam_Q
       and sum Lam_flat^2 vs N log N - N - N L(Q)
  (A') partial sums T(D) = -sum_{d<=D} mu(d) log d psi(N+2; d, 2) against 2 C_2 N
  (S)  Selberg average over shifts h<H of psi_2(N;h) - S(h) N
  (P)  parity witness: sum_{p<=N} lambda(p+2) log p
"""
import sys, math
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
M = N + 1000

# --- sieves ---------------------------------------------------------------
spf = np.zeros(M + 1, dtype=np.int64)
for p in range(2, int(M**0.5) + 1):
    if spf[p] == 0:
        idx = np.arange(p * p, M + 1, p)
        sel = idx[spf[idx] == 0]
        spf[sel] = p
z = spf == 0
z[:2] = False
spf[z] = np.nonzero(z)[0]
isprime = np.zeros(M + 1, dtype=bool)
isprime[2:] = spf[2:] == np.arange(2, M + 1)
primes = np.nonzero(isprime)[0]

Lam = np.zeros(M + 1)
Lam[primes] = np.log(primes)
for p in primes[primes <= int(M**0.5) + 1]:
    q = p * p
    while q <= M:
        Lam[q] = math.log(p)
        q *= p

# mu, Omega via spf
mu = np.ones(M + 1, dtype=np.int64)
Om = np.zeros(M + 1, dtype=np.int64)
rem = np.arange(M + 1, dtype=np.int64)
rem[0] = 1
active = rem > 1
while active.any():
    idx = np.nonzero(active)[0]
    p = spf[rem[idx]]
    r2 = rem[idx] // p
    Om[idx] += 1
    sq = (r2 % p) == 0
    mu[idx[sq]] = 0
    mu[idx] *= -1
    rem[idx] = r2
    active = rem > 1
mu[0] = 0

C2 = 1.0
for p in primes[1:]:
    C2 *= 1 - 1.0 / (p - 1) ** 2
S2 = 2 * C2
print(f"N={N}  2*C2={S2:.8f}")

def psi2(h):
    return float(np.dot(Lam[1:N + 1], Lam[1 + h:N + 1 + h]))

P2 = psi2(2)
print(f"psi_2(N)={P2:.1f}  S*N={S2*N:.1f}  diff={P2-S2*N:.1f}  diff/sqrt(N)={(P2-S2*N)/N**0.5:.3f}")

# --- (A) Lam_Q and B_Q -----------------------------------------------------
phi = np.arange(M + 1, dtype=np.float64)
for p in primes:
    phi[p::p] *= (1 - 1.0 / p)

def LamQ(Q):
    """Lam_Q(n) = sum_{q<=Q} mu(q) c_q(n)/phi(q) = sum_{d|n, d<=Q} g(d),
    g(d) = d mu(d) * sum_{q<=Q, d|q} mu(q)^2/phi(q)."""
    w = np.where(mu[:Q + 1] != 0, 1.0 / np.maximum(phi[:Q + 1], 1), 0.0)
    w[0] = 0
    out = np.zeros(M + 1)
    L = w.sum()
    for d in range(1, Q + 1):
        if mu[d] == 0:
            continue
        g = d * mu[d] * w[d::d].sum()
        out[d::d] += g
    return out, L

print("\n(A) Q, B_Q, psi2-S*N, gap, bound-scale x/Q+Q sqrt(x), sum flat^2, N logN - N - N L(Q)")
tot2 = float(np.dot(Lam[1:N + 1], Lam[1:N + 1]))
for Q in (10, 30, 100, 300, 1000):
    LQ, L = LamQ(Q)
    fl = Lam - LQ
    B = float(np.dot(fl[1:N + 1], fl[3:N + 3]))
    n2 = float(np.dot(fl[1:N + 1], fl[1:N + 1]))
    c1 = float(np.dot(LQ[1:N + 1], Lam[3:N + 3]))
    c2 = float(np.dot(LQ[1:N + 1], LQ[3:N + 3]))
    print(f"  Q={Q:5d} B_Q={B:12.1f} target={P2-S2*N:10.1f} gap={B-(P2-S2*N):10.1f} "
          f"scale={N/Q+Q*N**0.5:10.1f} |flat|^2={n2:13.1f} pred={tot2-N*L:13.1f} "
          f"corr2={B/n2:+.5f}  [LQ*Lam-SN={c1-S2*N:9.1f}, LQ*LQ-SN={c2-S2*N:9.1f}]")

# --- (A') type-I partial sums ---------------------------------------------
print("\n(A') D, T(D) = -sum_{d<=D} mu(d) log d psi(N+2;d,2), (T(D)-2C2 N)/N")
w2 = Lam[2:N + 3].copy()          # w2[n] = Lam(n+2), n=0..N
w2[0] = 0.0
cum = 0.0
marks = sorted(set(int(N ** e) for e in (0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.95, 1.0)))
mi = 0
logs = np.log(np.arange(1, N + 1, dtype=np.float64))
for d in range(1, N + 1):
    if mu[d] != 0 and d > 1:
        cum -= mu[d] * logs[d - 1] * w2[d::d].sum()
    while mi < len(marks) and d == marks[mi]:
        print(f"  D=N^{math.log(d)/math.log(N):.2f}={d:9d}  T(D)={cum:14.1f}  (T-2C2N)/N={(cum-S2*N)/N:+.5f}")
        mi += 1
print(f"  check T(N) vs psi_2(N): {cum:.1f} vs {P2:.1f}")

# --- (S) Selberg average over shifts --------------------------------------
def sing(h):
    if h % 2:
        return 0.0
    s = S2
    m = h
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

print("\n(S) H, sum_{0<h<H}(1-h/H)(psi_2(N;h)-S(h)N), ratio to N log^2 N, mean rel. error per shift")
Hmax = 400
errs = np.array([0.0] + [psi2(h) - sing(h) * N for h in range(1, Hmax)])
for H in (10, 30, 100, 200, 400):
    hs = np.arange(1, H)
    val = float(np.sum((1 - hs / H) * errs[1:H]))
    print(f"  H={H:4d}  sum={val:12.1f}  /(N log^2 N)={val/(N*math.log(N)**2):+.5f}  mean err/N={val/(H/2)/N:+.6f}")
print("  individual errors (psi_2(N;h)-S(h)N)/sqrt(N) for h=2,4,6,8,30,210:",
      [round(errs[h] / N**0.5, 2) for h in (2, 4, 6, 8, 30, 210)])

# --- (P) parity witness ---------------------------------------------------
lam = np.where(Om % 2 == 0, 1.0, -1.0)
pw = float(np.dot(Lam[1:N + 1] * isprime[1:N + 1], lam[3:N + 3]))
mw = float(np.dot(Lam[1:N + 1] * isprime[1:N + 1], mu[3:N + 3]))
print(f"\n(P) sum_p log p * lambda(p+2) = {pw:.1f}  ; with mu: {mw:.1f} ; N={N}, sqrt(N)={N**0.5:.0f}")

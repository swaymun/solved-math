"""Twin primes: what square-root (GRH-quality) information does and does not reach.

Part B: split Lambda = Lambda_R + (Lambda - Lambda_R), Lambda_R(n) = sum_{d|n, d<=R} mu(d) log(R/d).
  GRH for Dirichlet L-functions evaluates every correlation that contains a Lambda_R with
  R <= N^(1/2-eps) (primes in progressions to moduli <= R).  The twin-prime sum is then
      T = S N + Rem + o(N),   Rem = sum (Lambda-Lambda_R)(n) (Lambda-Lambda_R)(n+2),
  and GRH says nothing about Rem.  We print T, the three accessible correlations, Rem, and the
  only general bound available for Rem (Cauchy-Schwarz).
Part C: circle method.  Major arcs (q <= Q) versus minor arcs: contribution to T and L^2 mass.
Run: python3 -I n2_twin.py
"""
import math
import numpy as np

N = 1 << 21
C2 = 0.6601618158468696
SING = 2 * C2  # singular series for h = 2


def mangoldt_and_mu(M):
    lam = np.zeros(M + 1)
    mu = np.ones(M + 1, dtype=np.int8)
    isp = np.ones(M + 1, dtype=bool)
    isp[:2] = False
    for p in range(2, M + 1):
        if isp[p]:
            isp[2 * p :: p] = False
            mu[p::p] *= -1
            mu[p * p :: p * p] = 0
            pk = p
            lp = math.log(p)
            while pk <= M:
                lam[pk] = lp
                pk *= p
    mu[0] = 0
    return lam, mu


def main():
    M = N + 2
    lam, mu = mangoldt_and_mu(M)
    a, b = lam[1 : N + 1], lam[3 : N + 3]
    T = float(a @ b)
    print("N = %d,  T = sum Lambda(n)Lambda(n+2) = %.1f,  S*N = %.1f,  T/(S N) = %.5f"
          % (N, T, SING * N, T / (SING * N)))
    print("sum Lambda^2 = %.1f  (= N log N - N approx %.1f)" % (float(a @ a), N * math.log(N) - N))

    print("\nPart B: level-R truncation")
    print("%6s %10s %10s %10s %10s %12s %14s" % ("theta", "R", "<L,L_R>", "<L_R,L>", "<L_R,L_R>",
                                                   "Rem/(S N)", "CS bound/(S N)"))
    for theta in (0.2, 0.3, 0.4, 0.5):
        R = int(N**theta)
        lr = np.zeros(M + 1)
        for d in range(1, R + 1):
            if mu[d]:
                lr[d::d] += mu[d] * math.log(R / d)
        ar, br = lr[1 : N + 1], lr[3 : N + 3]
        c1, c2, c3 = float(a @ br), float(ar @ b), float(ar @ br)
        rem = T - c1 - c2 + c3
        cs = math.sqrt(float((a - ar) @ (a - ar)) * float((b - br) @ (b - br)))
        s = SING * N
        print("%6.2f %10d %10.4f %10.4f %10.4f %12.4f %14.3f" % (theta, R, c1 / s, c2 / s, c3 / s,
                                                              rem / s, cs / s))

    print("\nPart C: circle method (FFT length 2N)")
    L = 2 * N
    f = np.zeros(L)
    f[1 : N + 1] = lam[1 : N + 1]
    g = np.zeros(L)
    g[1 : N + 3] = lam[1 : N + 3]
    F, G = np.fft.fft(f), np.fft.fft(g)
    k = np.arange(L)
    # T = sum_n f(n) g(n+2) = (1/L) sum_k conj(F_k) G_k e(2k/L)
    integrand = (np.conj(F) * G * np.exp(2j * math.pi * 2 * k / L)).real / L
    print("check: sum of integrand = %.1f (T = %.1f)" % (integrand.sum(), T))
    mass = (np.abs(F) * np.abs(G)) / L
    print("%5s %12s %14s %14s %16s %12s" % ("Q", "major frac", "major T/(S N)", "minor T/(S N)",
                                             "minor |.| /(S N)", "sup minor"))
    for Q in (10, 30, 100, 300):
        major = np.zeros(L, dtype=bool)
        for q in range(1, Q + 1):
            h = max(1, int(L * Q / (q * N)))
            for aa in range(q):
                if math.gcd(aa, q) == 1:
                    c = int(round(aa * L / q))
                    idx = np.arange(c - h, c + h + 1) % L
                    major[idx] = True
        s = SING * N
        supm = np.abs(F[~major]).max()
        print("%5d %12.5f %14.4f %14.4f %16.3f %12.4f" % (
            Q, major.mean(), integrand[major].sum() / s, integrand[~major].sum() / s,
            mass[~major].sum() / s, math.log(supm) / math.log(N)))
    print("(last column: log sup_minor |S| / log N; GRH-quality bound is about 3/4 at q ~ sqrt N)")


main()

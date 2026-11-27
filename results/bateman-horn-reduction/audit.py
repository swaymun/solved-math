# Numerical audit of the Lean Bateman-Horn statement. Mirrors the Lean definitions literally.
import math, sys
LIM = 3_000_000
def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return s
PS = sieve(LIM)
primes = [i for i in range(LIM+1) if PS[i]]
def is_prime(m):
    if m < 2: return False
    if m <= LIM: return bool(PS[m])
    # deterministic Miller-Rabin for 64-bit
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if m % p == 0: return m == p
    d=m-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,m)
        if x in (1,m-1): continue
        for _ in range(s-1):
            x=x*x%m
            if x==m-1: break
        else: return False
    return True
def ev(f,n):  # f = coefficient list, low to high
    r=0
    for c in reversed(f): r=r*n+c
    return r
def omega(polys,p):  # number of residue classes mod p where some f vanishes (Lean OmegaP)
    return sum(1 for n in range(p) if any(ev(f,n)%p==0 for f in polys))
def schinzel(polys, bound=200):
    return all(omega(polys,p)<p for p in primes if p<bound)
def partial_product(polys,N):
    k=len(polys); prod=1.0; out={}
    marks=[10**i for i in range(1,8) if 10**i<=N]+[N]
    mi=0
    for p in primes:
        while mi<len(marks) and p>=marks[mi]:
            out[marks[mi]]=prod; mi+=1
        if p>=N: break
        prod*= (1-1/p)**(-k)*(1-omega(polys,p)/p)
    while mi<len(marks): out[marks[mi]]=prod; mi+=1
    return out
def count(polys,x):  # Lean CountSimultaneousPrimes: n in range(floor(x)+1), natAbs prime
    return sum(1 for n in range(int(x)+1) if all(is_prime(abs(ev(f,n))) for f in polys))
def li_k(x,k,steps=200000):
    # integral_2^x dt/log^k t (Simpson)
    a,b=2.0,float(x); h=(b-a)/steps; s=0
    for i in range(steps+1):
        t=a+i*h; w=1 if i in (0,steps) else (4 if i%2 else 2)
        s+=w/math.log(t)**k
    return s*h/3
def li_f(polys,x,steps=200000):
    # integral over t in [t0,x] of dt / prod log|f_i(t)|  (the sharper Bateman-Horn main term)
    t0=2.0
    while any(abs(ev(f,t0))<=2 for f in polys) or any(ev(f,t)<=2 for f in polys for t in (t0,t0+1,t0+7)): t0+=1
    # move past the last real root region
    for f in polys:
        while any(ev(f,t0+j)<=2 for j in range(0,2000,1)): t0+=1
    a,b=t0,float(x); h=(b-a)/steps; s=0
    for i in range(steps+1):
        t=a+i*h; w=1 if i in (0,steps) else (4 if i%2 else 2)
        pr=1.0
        for f in polys: pr*=math.log(ev(f,t))
        s+=w/pr
    return s*h/3
cases = {
 '{X}': [[0,1]],
 '{2X+1}': [[1,2]],
 '{6X+5}': [[5,6]],
 '{X-5}': [[-5,1]],
 '{X,X+2}': [[0,1],[2,1]],
 '{X,2X+1}': [[0,1],[1,2]],
 '{X,X+2,X+6}': [[0,1],[2,1],[6,1]],
 '{X^2+1}': [[1,0,1]],
 '{X^2+X+41}': [[41,1,1]],
 '{X^2-1000001}': [[-1000001,0,1]],
 '{X^3-2}': [[-2,0,0,1]],
 '{X,X^2+X+1}': [[0,1],[1,1,1]],
 '{X^4+1}': [[1,0,0,0,1]],
}
NP = 20000   # primes < NP for the product (omega is O(p*deg) per prime)
X = int(sys.argv[1]) if len(sys.argv)>1 else 1_000_000
for name,polys in cases.items():
    assert schinzel(polys), name
    pp = partial_product(polys,NP)
    C = pp[NP]; k=len(polys); D=1
    for f in polys: D*= (len(f)-1)
    cnt = count(polys,X)
    pred = C/D*X/math.log(X)**k
    predli = C*li_f(polys,X)
    print(f'{name:16s} k={k} D={D} prod(N=10^2,10^3,10^4,2e4)=' + ','.join(f'{pp[m]:.4f}' for m in (100,1000,10000,NP))
          + f'  count({X})={cnt}  /lean_rhs={cnt/pred:.4f}  /li_form={cnt/predli:.4f}')

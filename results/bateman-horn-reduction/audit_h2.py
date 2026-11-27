# Sanity check of hypothesis H2 of the reduction: partial sums of (omega_f(p) - 1)/p over primes p < N.
# Root counts use closed forms, each checked against brute force for p < 2000.
LIM = 10_000_000
s = bytearray([1])*(LIM+1); s[0]=s[1]=0
for i in range(2,int(LIM**0.5)+1):
    if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
def leg(a,p): 
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def w_x2p1(p): return 1 if p==2 else 1+leg(-1,p)
def w_x2xp41(p): return (1 if p==2 and False else (0 if p==2 else 1+leg(-163,p)))
def w_x3m2(p):
    if p in (2,3): return 1
    if p%3==2: return 1
    return 3 if pow(2,(p-1)//3,p)==1 else 0
def w_x4p1(p): return 1 if p==2 else (4 if p%8==1 else 0)
def brute(f,p): return sum(1 for n in range(p) if f(n)%p==0)
fs = {'X^2+1':(w_x2p1,lambda n:n*n+1),'X^2+X+41':(w_x2xp41,lambda n:n*n+n+41),'X^3-2':(w_x3m2,lambda n:n**3-2),'X^4+1':(w_x4p1,lambda n:n**4+1)}
for name,(w,f) in fs.items():
    assert all(w(p)==brute(f,p) for p in range(2,2000) if s[p]), name
    tot=0.0; out=[]; mark=10**3
    for p in range(2,LIM+1):
        if p==mark: out.append(f'N=1e{len(str(mark))-1}: {tot:+.5f}'); mark*=10
        if s[p]: tot+=(w(p)-1)/p
    out.append(f'N=1e7: {tot:+.5f}')
    print(f'{name:10s}', '  '.join(out))

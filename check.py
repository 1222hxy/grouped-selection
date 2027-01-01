"""Arithmetic and small-instance checks for the preprint. Python 3.10+, stdlib.
These do not prove any of the universal or asymptotic claims.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import sqrt
from random import Random


def constants(d):
    assert d >= 8
    j = (9*d-1)//16
    a = Q(3*j*j+3*j+1, 4*j+2)
    K = a-Q(2*j*j, d)+Q(j**3, d)/a
    E = lambda r: Q(2*r*r, d)*(r/a-1)
    delta = d-j-1-E(j)/(E(j+1)-E(j))
    T = (d-j-delta)*E(j)
    assert T == (d-j-1-delta)*E(j+1)
    B = (a+delta)*K+T
    assert E(j) < K < E(j+1)
    assert (a+d-j-1)*K < B < (a+d-j)*K
    m = Q(2*j+1, 2)
    beta = m-Q(9*d, 16)
    assert K == Q(27*d,128)+(Q(7,18)-2*beta**2/3)/d+1/(16*m)-8/(9*d*(12*m*m+1))
    assert Q(31,100) < d*(K-Q(27*d,128)) < Q(52,100)
    return j,a,K,delta,B


def secants():
    for q,z,A,B in [
        ('.18','.655','.907','.920'), ('.185','.655','.887','.899'),
        ('1/3','.63','.616','.589'), ('.47','.60','.596','.544'),
        ('.52','.59','.620','.560')]:
        q,z,A,B = map(Q,(q,z,A,B))
        D = 1-q*q
        y = 2*q/D+z/q
        v = z*(1-z)
        assert v*y+q*((1-2*z)*y+v/q)**2/2 < A
        assert Q(62,100)/(4*q*D*D) < B
    for d,upper,lower,dev,cap in [(8,'7/32','.293','.105','.981'),
                                  (9,'1939/9000','.270','.101','.994'),
                                  (10,'.2162','.270','.092','.990')]:
        upper,lower,dev,cap = map(Q,(upper,lower,dev,cap))
        K=constants(d)[2]
        c=5/(9*K)
        U=c/(4*(1-c))-Q(32,27)*(K-Q(27*d,128))
        if d==10:
            c,U=Q(264,1000),Q(527,1000*d)
        assert K/d < upper and U < (Q(1,2)-lower)**2
        assert d*dev-c/(2*(1-c)) > 0
        assert U*(d+c/(1-c)) < (d*dev-c/(2*(1-c)))**2
        assert Q('1.515')*upper*(1-lower)/(Q(1,4)-dev**2)<cap


def symmetric_witness(d,n,dp):
    j,a,K,delta,B = constants(d)
    p=a/(n-delta)
    def cost(m):
        return (Q(round(m*p),m)-p)**2/(p*(1-p))
    def lower(r):
        y=(n-d+r)*p
        return p/(1-p)*(1-Q(r,d)*max(0,1-max(0,r/y-1)**2))
    def feasible(r):
        m,k=divmod(n-d+r,r)
        return ((d-r)*cost(1)+(r-k)*cost(m)+k*cost(m+1))/d
    lo=min(map(lower,range(d+1)))
    hi=min(feasible(j),feasible(j+1))
    assert lo<=hi
    def residual(A):
        return f'{float(n*(n*A-K)):.8f}'
    exact='-'
    if dp:
        costs=[None]+[cost(m) for m in range(1,n+1)]
        prev=costs
        for r in range(2,d+1):
            cur=[None]*(n+1)
            for i in range(r,n+1):
                cur[i]=min(prev[i-m]+costs[m] for m in range(1,i-r+2))
            prev=cur
        assert lo<=prev[n]/d<=hi
        exact=residual(prev[n]/d)
    print(f'{d:2d} {n:6d} {residual(lo):>13} {exact:>13} {residual(hi):>13} {float(B):>13.8f}')


def scalar():
    rng=Random(20270101)
    tests=0
    for _ in range(350):
        N=rng.randint(2,6)
        h=[rng.randint(1,40) for _ in range(N)]
        y=[rng.randint(-8,8) for _ in range(N)]
        if len(set(y))==1:
            continue
        mu=sum(a*b for a,b in zip(h,y))/sum(h)
        var=sum(a*(b-mu)**2 for a,b in zip(h,y))/sum(h)
        k=N*max(h)/sum(h)
        for n in range(1,7):
            def error(S):
                est=sum(h[j]*y[j] for j in S)/sum(h[j] for j in S)
                return (est-mu)**2/var
            actual=min(map(error,combinations_with_replacement(range(N),n)))
            rho=2*k/(2*n-1+sqrt((2*n-1)**2+4*k*(k-1)))
            assert actual<=rho+1e-11
            tests+=1
    print(f'Scalar bound checked on {tests} finite instances.')


if __name__=='__main__':
    for d in range(8,1001):
        constants(d)
    secants()
    print('Rational checks passed. d=8 parameters (j,a,K,delta,B)')
    print(*constants(8))
    print('Shifted symmetric witness, scaled residual n^2(A-K/n)')
    print(' d      n         lower      exact DP      feasible         limit')
    for n in (80,160,320,640,1280,2560,10240,40960):
        symmetric_witness(8,n,n<=320)
    scalar()

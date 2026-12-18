#!/usr/bin/env python3
"""Exact arithmetic examples for simplex counts, shifts and local ideals. These are separate from Lean verification."""
from math import comb, gcd
from fractions import Fraction
from itertools import product

def size(q,d):
    return comb(q+d,q)

def guarantee(n,q,m,l,h):
    return max(0,size(q,l)-size(n-1,m+h)//size(n-q,h))

def example():
    n=3
    delta=Fraction(1,16)
    reference_C=2*(2*n+3)**n
    reference_M=2*reference_C//delta+1
    reference_d=4*(n+1)*((2*reference_M+2)*(n+1))**(n-1)
    M=4//delta-2+1
    L=4*n+1
    cutoff_d=L**2*(M*L+1)**(n-1)
    print('Reference estimate, first admissible M and associated d',reference_M,reference_d)
    print('Cutoff estimate, t=2 first admissible M and associated d',M,cutoff_d)
    assert (reference_M,reference_d,M,cutoff_d)==(46657,2229216219136,63,113635600)
    d=210000
    print('Cutoff estimate, exact test for d =',d)
    print('q   low   shift   D   lower   63*lower-31*D')
    for q,h in enumerate([d,70000,35000,0]):
        l=d-h
        c=guarantee(n,q,M*d,l,h)
        D=size(q,d)
        assert delta*M*c>(2-delta)*D
        print(q,l,h,D,c,M*c-31*D)
    for n,M,t in product(range(1,9),[1,2,5,63,255],[1,2,3,11,63]):
        T=t+2
        L=T*n+1
        h=L*(M*L+1)**(n-1)
        d=L*h
        for q in range(n+1):
            assert t*size(q,d) <= T*guarantee(n,q,M*d,d-h,h)
    print('General cutoff checks passed for 1,100 parameter choices')

def sample():
    # One complex coordinate has two residues. Enumerate one copy, then square.
    n=16
    def times(v):
        a,b,c=v
        return (a,(a+2*b+4*c)%n,(a+4*b+16*c)%n)
    image={times(x) for x in product(range(n),repeat=3)}
    index=(n**3//len(image))**2
    det_bound=2**(0+1+2)*2
    degree_bound=2**2*2
    g=gcd(degree_bound,n)
    assert index==256 and g**6==262144 and det_bound**6==16777216
    assert all(tuple(g*x%n for x in v) in image for v in product(range(n),repeat=3))
    print('Two-copy sample. Exact index, local upper bound, determinant upper bound',index,g**6,det_bound**6)

def degree(n,q,M,t):
    T=t+2
    r=n-q
    L=max(1, (T*q*r+r)//(r+1))
    C=(M+1)**q * (M*L+1)**r
    h=T*C//(M*L)+1
    return L*h,h

def lower(n,q,d,m,h):
    assert 0 <= q <= n and 0 <= h <= d and d > 0
    r=n-q
    a=(d+q)*(r+1)
    D=size(q,d)
    B=size(r,h)
    # The single rounding here is upward, after summing all orders.
    return max(0,( (m+1)*(a-q*r*h)*D*B-a*size(n,m+h)+a*B-1)//(a*B))

def joint():
    print('Joint numerical tests. The floors in this comparison are illustrative.')
    for den,d,M,shifts in [(16,7300,38,[7300,4300,2100,0]),
                           (64,500000,152,[500000,295000,145000,0])]:
        print('floor = 1/'+str(den),'d =',d,'m =',M*d)
        print('q   shift   lower   upper   difference')
        for q,h in enumerate(shifts):
            lo=lower(3,q,d,M*d,h)
            hi=((den*(q+1)-1)*d*size(q,d))//(q+1)
            assert lo > hi
            print(q,h,lo,hi,lo-hi)
    print('Joint estimate, t=2, floor 1/16, q M d m')
    for q in range(4):
        M=32-2//(q+1)
        d,h=degree(3,q,M,2)
        assert M >= 2*(16-Fraction(1,q+1)) > M-1
        assert lower(3,q,d,M*d,h) > ((16*(q+1)-1)*d*size(q,d))//(q+1)
        print(q,M,d,d*M)
    count=0
    for n,M,t in product(range(1,9),[1,2,5,32,63,255],[1,2,3,11,63]):
        for q in range(n+1):
            d,h=degree(n,q,M,t)
            assert t*((M*d+1)*size(q,d)) <= (t+2)*lower(n,q,d,M*d,h)
            count+=1
    print('General degree checks passed for',count,'parameter choices')
    # Enumerate small cases independently of the closed formulas.
    for n in range(1,6):
        for q in range(n+1):
            r=n-q
            for d in range(1,8):
                for h in range(d+1):
                    shifts=[sum(x) for x in product(range(h+1),repeat=r) if sum(x)<=h]
                    assert len(shifts)==size(r,h)
                    assert (r+1)*sum(shifts)==r*h*len(shifts)
                    room=sum(size(q,d-j) for j in shifts)
                    assert (r+1)*(d+q)*room >= ((r+1)*(d+q)-q*r*h)*size(q,d)*len(shifts)
                    for m in [0,1,4,13]:
                        assert sum(size(n-1,j+h) for j in range(m+1)) <= size(n,m+h)
    print('Shift counts, degree sums and cumulative derivative counts passed.')

def marked_degree(n,q,M,t):
    # η and the policy for M are independent of this integer comparison.
    r=n-q
    T=t+2
    L=max(1,(T*q*r+r)//(r+1))
    cost=(M+1)**q * (M*L+1)**r
    h=(T*cost-1)//(M*L*comb(n,q))+1
    return L*h,h

def check_marked():
    count=0
    for n,M,t in product(range(1,9),[1,2,5,32,63,255],[1,2,3,11,63]):
        for q in range(n+1):
            r=n-q
            d,h=marked_degree(n,q,M,t)
            unmarked,shift=degree(n,q,M,t)
            m=M*d
            assert (h-1)*comb(n,q) <= shift-1 and 0<d<=unmarked
            assert size(n,m+h)*comb(n,q)==size(q,m+h)*size(r,m+h+q)
            assert (t+2)*size(n,m+h) <= m*size(q,d)*size(r,h)
            assert t*((m+1)*size(q,d)) <= (t+2)*lower(n,q,d,m,h)
            count+=1
    print('Marked degree and contraction tests passed for',count,'parameter choices')
    for eta in [Fraction(1,100),Fraction(1,4),Fraction(3,8),Fraction(99,100)]:
        for i in range(1,101):
            delta=eta*i/404
            beta=1-2*delta
            a=(2*delta+eta/2)/2
            b=(eta/2-a)/3
            assert 0 < b and 0 < a < eta/2 and 0 < 1-a < beta < 1
            assert a+2*b < eta/2 == a+3*b
            assert delta==(1-beta)/2
    print('Reserve and height exponents passed for 400 rational choices')
    for n in [3,6]:
        print('η=1/4 t=2 n=',n,'  q | reference M,d,m | rate-only M,d,m | marked M,d,m')
        for q in range(n+1):
            row=[]
            for delta,select in [(Fraction(1,96),degree),(Fraction(1,16),degree),
                                 (Fraction(1,16),marked_degree)]:
                slope=2/delta-Fraction(2,q+1)
                M=-(-slope.numerator//slope.denominator)
                d,h=select(n,q,M,2)
                m=M*d
                assert M-1<slope<=M
                assert delta*lower(n,q,d,m,h) > (1-delta/(q+1))*d*size(q,d)
                row.append((M,d,m))
            if (n,q)==(3,1):
                assert row==[(191,1324806,253037946),(31,36486,1131066),(31,12162,377022)]
            print(q,*row)

def check_slices():
    # Compare two independent counts of the allowed starting dimensions.
    def multisets(s,k):
        return comb(s+k-1,k) if k else 1
    def slices(q,r,d,h):
        return sum(multisets(d-h,q-i)*size(i+r,h) for i in range(q+1))
    def width(n,x):
        return comb(x+n-1,n)
    def gain(n,q,d,l,b,h):
        assert 0<=h<=d
        a=b*slices(q,n-q,d,h)+width(n,l+h)-width(n,l+b+h)
        return max(0,a)//size(n-q,h)
    t=0
    for q,r,d in product(range(7),range(7),range(16)):
        for h in range(d+1):
            v=slices(q,r,d,h)
            direct=sum(multisets(r,k)*size(q,d-k) for k in range(h+1))
            assert v==direct
            if h==d: assert v==size(q+r,d)
            t+=1
    print('Exact slice identity:',t,'comparisons including zero-dimensional cases')
    t=0
    for n,L in product(range(1,10),[1,2,3,7,16,47,101]):
        d=((2*L+1)**n-1)//L+1
        m=2*L*d
        for q in range(n+1):
            A=size(n,d); D=size(q,d); F=size(n-q,d); B=comb(n,q)
            assert D*F<=B*A and (2*L+1)**n<=L*d
            assert size(n,m+d)<=L*d*A
            assert ((m+1)*A-size(n,m+d))*B>=(L*d+1)*D*F
            t+=1
    print('Full shift inequalities:',t,'choices')
    d,b=5000,20000
    expected=[129404,388316882,1156781880418,2782485450120000]
    print('Slices, n=3, δ=1/16, d=5000, m=179999')
    print('q   lower   upper   difference')
    for q,(h,s) in enumerate([(5000,0),(1000,450),(200,300),(0,0)]):
        lower=sum(gain(3,q,d,i*b,b,h+i*s) for i in range(9))
        upper=((16*(q+1)-1)*d*size(q,d))//(q+1)
        assert lower==expected[q] and lower>upper
        print(q,lower,upper,lower-upper)
    # This example illustrates the count itself under the specified rate.
    # It does not assign that rate to every approximation datum.

def check_rate():
    # Take beta arbitrarily near either open endpoint on these rational grids.
    cases=0
    for eta in [Fraction(1,10**9), Fraction(1,100), Fraction(1,4), Fraction(3,8),
                Fraction(99,100), 1-Fraction(1,10**9)]:
        for step in range(1,101):
            beta=1-eta*step/202
            eta0=(1-beta)/2
            assert 1-eta/2 < beta < 1
            assert 0 < eta0 < eta/4
            assert 4/eta <= 1/eta0 <= (3-eta0)/eta0
            for d in (1,2,127,10**9):
                assert (3-eta0)/(2*eta0)*(2*d)==(3-eta0)/eta0*d
            cases+=1
    print('fixed-rate comparison passed for', cases, 'rational pairs')

def check_sharpening():
    # Dimensions of the truncated local ring and its principal-ideal quotient.
    # These tests check only the scalar consequences of the Taylor argument.
    def jets(h,t):
        return size(h,t-1) if t>0 else 0
    def total(h,b):
        return comb(h+max(0,b),h+1)
    for h,b,r in product(range(1,7),range(1,32),range(1,13)):
        codim=sum(jets(h,a)-jets(h,a-r) for a in range(1,b+1))
        assert codim==total(h,b)-total(h,b-r)
        assert codim<=r*jets(h,b)
    cases=0
    for N,d,C in product(range(1,9),range(1,10),
                         [Fraction(0),Fraction(1,3),Fraction(3),Fraction(31,8),Fraction(163,2)]):
        L=C.numerator//C.denominator+2
        m=d*L**N+1
        b=L*m
        assert L>C+1
        for h in range(1,N+1):
            q=size(h,m)
            assert jets(h,b)<=q*L**h
            for r in range(1,d+1):
                codim=total(h,b)-total(h,b-r)
                assert codim<=r*jets(h,b)
                assert b*q-codim >= (L*m-d*L**h)*q > (L-1)*m*q > C*m*q
                cases+=1
    print('auxiliary degree and telescoping inequalities passed for',cases,'choices')
    cases=0
    for h,d,n in product(range(1,9),range(1,20),range(1,25)):
        q=size(h,d)
        # Count once by monomial degree and once by vanishing order.
        weight=sum(min(k,n)*comb(h+k-1,h-1) for k in range(1,d+1))
        assert weight==sum(q-jets(h,j) for j in range(1,min(d,n)+1))
        assert (h+1)*weight<=h*d*q
        assert ((h+1)*weight==h*d*q)==(n>=d)
        cases+=1
    print('homogeneous flag weight passed for',cases,'choices')


def check_curves():
    # Independent exact column reduction for H = {y=0}, u(t) = (t,P(t)).
    # Compare the two restricted ranks with the order of the ideal (P).
    def rank(columns, a):
        pivots={}
        for col in columns:
            v=list(map(Fraction,col[:a]))
            for i in range(a):
                if not v[i]:
                    continue
                if i not in pivots:
                    pivots[i]=[x/v[i] for x in v]
                    break
                v=[x-v[i]*y for x,y in zip(v,pivots[i])]
        return len(pivots)
    def multiply(a,b,n):
        return [sum(a[k]*b[t-k] for k in range(t+1)) for t in range(n)]
    curves=[[0],[0,2,-3],[0,0,1],[0,0,1,-1,1],[0,0,0,-2,3],[0,0,0,0,0,1]]
    total=0
    for polynomial,d,n in product(curves,range(1,6),range(1,10)):
        D=max(d,n-1)
        P=(polynomial+[0]*n)[:n]
        r=next((i for i,c in enumerate(P) if c),n)
        power=[1]+[0]*(n-1)
        low=[([0]*i+power)[:n] for i in range(d+1)]
        ideal=[]
        for j in range(1,D+1):
            power=multiply(power,P,n)
            ideal.extend(([0]*i+power)[:n] for i in range(D-j+1))
        dims=[]
        for a in range(1,n+1):
            width=d+1-rank(ideal+low,a)+rank(ideal,a)
            assert width==d+1-min(d+1,a,r)
            dims.append(width)
            total+=1
        if polynomial==[0,0,1] and d==2 and n==5:
            assert dims==[2,1,1,1,1] and sum(dims)==6
    print('projected flags and local ideals agree in',total,'exact curve tests')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization to enable assertions')
    example()
    sample()
    joint()
    check_marked()
    check_slices()
    check_rate()
    check_sharpening()
    check_curves()

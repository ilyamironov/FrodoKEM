"""Reproduce the probability bounds in FrodoKEM-CCA-CPA-theorems.pdf.

Run python3 -B bounds.py. Use --check to recompute the three statistical
and change-of-measure certificates. Use --write to regenerate the CSV.
With --tex, also check the embedded table rows of the standalone .tex source.
The single-user table inputs are checked separately by FailureBounds.py.
All probability upper bounds use integer and rational arithmetic.
"""
import csv, sys, io
from pathlib import Path
from math import comb, isqrt
from fractions import Fraction as F
from decimal import Decimal as Dec, localcontext
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "GHS25/Correctness"))
from correctness import DATA, USERS, certificate
from selector import PARAMS, selector
from functools import lru_cache

CASES = [(1,1), (1,2**64), (2**32,2**64)]
W = 1 << 64  # decapsulations in both models
Q = 3*W
def xof_cap(N): return N + 3*W
PREC = 640
GRID = 1 << PREC

def ceil_div(a,b): return -(-a//b)
def upper(x): return F(ceil_div(x.numerator*GRID, x.denominator), GRID)
def root(x):
    x=F(x)
    if x==0: return F(0)
    return F(1+isqrt(x.numerator*GRID**2//x.denominator), GRID)

@lru_cache(None)
def exp_bound(m):
    """Ceiling on the dyadic grid of 2^(-m/1000), checked by powering."""
    with localcontext() as c:
        c.prec=222
        k=int(Dec(2)**(PREC-Dec(m)/1000))+1
    target=1<<(1000*PREC-m)
    if not (k-1)**1000<=target<=k**1000: raise ArithmeticError(m)
    return F(k,GRID)

def bits(x):
    """Greatest certified hundredth-bit on upward rounded x, or vacuous."""
    if x>=1: return 'vacuous'
    k=int(upper(x)*GRID)
    if k<=0: raise ArithmeticError('nonpositive loss')
    num=k**100
    a,b=0,PREC*100+1
    while b-a>1:
        mid=(a+b)//2
        if num<<mid <= GRID**100: a=mid
        else: b=mid
    if not (num<<a)<=GRID**100<(num<<(a+1)): raise ArithmeticError(x)
    return f'{a//100}.{a%100:02d}'

def correction(u,R,b,one,worst,coherent):
    """Shared expansion correction. The oracle device is controlled XOR."""
    extra=4*b*b if coherent else b
    return worst*F(comb(u,2)+extra*u,R)+root(u*one/R)

def failure(n,u,c,*,exponent=False):
    ell,d,counts,*_,stat=DATA[n]
    one=exp_bound(100*d)
    if u==1: return one,one
    assert u==USERS
    worst=exp_bound(stat)
    independent=exp_bound(PARAMS[n][-1])
    b=xof_cap(u*c)
    R=1<<(2*ell)
    # Common envelope covers the classical and coherent cases.  The
    # normal-form advantage threshold 1/(2u) doubles the independent term.
    C=max(correction(u,R,b,one,worst,mode) for mode in (False,True))
    selected=2*independent+C
    assert selected<worst
    if exponent: return bits(selected)
    # The table uses the outward-rounded common rate printed above it.
    rounded=exp_bound(int(bits(selected).replace('.',''))*10)
    assert selected<=rounded
    return worst,rounded

def check_coefficients(n):
    ell,d,counts,*_,stat=DATA[n]
    scale,fresh,stat_upper=certificate(n)
    assert fresh<=stat_upper and (stat_upper**1000 << stat) <= scale**1000
    sc,coef=selector(n)
    assert (coef**1000 << PARAMS[n][-1]) <= sc**1000
    print(n,'statistical and shifted-moment certificates passed',flush=True)

# Integer coefficients of equation (3), in table order.
KAPPA=(32,171)
SMALL_KAPPA=(100,400)
THRESHOLD=1<<26
PHASE=F(5,3)
ONCE_GUESS=16*PHASE

def check_kappa():
    """Check the phase inequality and the endpoints in PublicOracles.md."""
    # Quadratic forms in coefficient order A^2, AB, B^2. The difference
    # is a nonnegative linear combination of (2A - 3B)^2 and B^2.
    slack=(PHASE-1,-2,PHASE)
    assert slack==tuple(F(a+b,6) for a,b in zip((4,-12,9),(0,0,1)))
    assert 0<PHASE<=2 and ONCE_GUESS==F(80,3)
    # 16(t-d)sqrt(d) <= 32 t^(3/2)/(3 sqrt(3)).
    assert F(32**2,27) < F('6.16')**2
    assert 2*F(512,3)**2 < (F('247.52')-F('6.16'))**2
    def envelope(t,invroot,once):
        return (once+F('6.16')*invroot+F(83,t),
                F(512,3)+F('247.52')*invroot+F(147,t))
    # Large t uses the sharper one-pass estimate.
    assert isqrt(THRESHOLD)**2==THRESHOLD
    large=envelope(THRESHOLD,F(1,isqrt(THRESHOLD)),ONCE_GUESS)
    assert all(x<=k for x,k in zip(large,KAPPA))
    # Small t needs only the original one-pass estimate.
    assert F(1,3)<F(3,5)**2
    assert all(x<=k for x,k in zip(envelope(3,F(3,5),32),SMALL_KAPPA))
    assert all(g+F('6.16')+F(83,2)<=k for g,k in zip((32,160),SMALL_KAPPA))
    # At t=1, Qd=0 and the mixed term vanishes.
    m=2**128
    upper1=16*(1+2*root(2))+F(32,m)+2*root(5+F(8,m))+F(1,m*m)
    assert upper1<66 and all(g+66<=k for g,k in zip((32,320),SMALL_KAPPA))
    # At table budgets 171 / (512/3) = 513/512.
    assert F(KAPPA[1]*3,512)==F(513,512)
    assert 513**1000 < (512**1000 << 3)

def evaluate(n,u,c,delta):
    ell,_,counts,*_=DATA[n]
    M=1<<ell
    R=Sigma=M**2
    N=u*c
    H=comb(N,2)
    T=1+F(H,Sigma)
    # Match gamma_split in Figure5/ExpansionExponents.lean. Check the
    # majorant directly against the atom probabilities from Table 3.
    exception_bits={640:9600,976:14720,1344:9600}[n]
    eta=F(1,1<<(128+4*ell+exception_bits))
    assert F(max(counts),2**16)**(n*8) <= eta
    assert 2**128*R**2*eta==F(1,1<<exception_bits)
    beta=2**128*R**2*eta
    assert max(beta,eta)<=F(1,M**3)
    dup=comb(u,2)*(F(1,R)+eta)
    digest=F(comb(u,2),M)
    g=f=d=W
    classical=(g*delta+F(g+f+d,M)*T+digest+F(N*(2*g+f+2*d)+3*H,M*Sigma)
               +dup+d*(F(1,R)+beta))
    # Equation (2). Retain the full formula above for comparison.
    base=g*delta+F(g+f+d,M)*T+digest
    compact=base+3*T/M
    assert base<=classical<=compact<=base*(1+F(1,2**64))
    assert bits(classical)==bits(compact)
    out=[bits(compact)]
    t=Q+d
    L=isqrt(2*t-1)+1
    assert (L-1)**2<2*t<=L**2
    K=F(4*L**2-1,3)
    phi=(2*Q*root(2*delta)+F(2*d,M)*(1+root(T)))**2
    J=F(8,M)*(Q*root(d)+d*(T+2*root(2)))
    I=2*root(N*(F(5,R)+F(4*(Q+N),M*Sigma)))
    E=2*phi+2*J+I+F(2*H,M*Sigma)+digest+dup+beta
    # Equation (3) includes the digest term for every u. All page 7
    # rows use the large-budget coefficients and have N <= t^2.
    assert t>=THRESHOLD and N<=t*t
    main=16*Q**2*delta+digest
    # For one pass the original unabsorbed guess already costs 32.
    # The sharper phase estimate reduces it to 80/3 before absorption.
    # Comparing the rounded results with the original expression also
    # verifies that the existing numerical certificates still suffice.
    original=E+32*t*t*T/M
    refined=E+ONCE_GUESS*t*t*T/M
    short=main+KAPPA[0]*t*t*T/M
    assert refined<=short<=original
    assert bits(original)==bits(short)
    out.append(bits(short))
    # Amplification uses the original monitor estimate throughout.
    leading=main+64*K*t*T/M
    detailed=E+64*K*t*T/M
    short=main+KAPPA[1]*t*t*T/M
    assert 4*L**2-1>=8*t
    assert leading<=detailed<=short<=leading*F(513,512)
    assert bits(detailed)==bits(short)
    out.append(bits(short))
    return out

def allrows():
    for n in DATA:
        if '--check' in sys.argv: check_coefficients(n)
        for u,c in CASES:
            pair=failure(n,u,c)
            st,dl=(evaluate(n,u,c,p) for p in pair)
            yield (n,u,c,*(v for p in zip(st,dl) for v in p))

def texrow(row):
    n,u,c,*v=row
    def pow2(x):return '$1$' if x==1 else '$2^{'+str(x.bit_length()-1)+'}$'
    entries = [r'\vac' if x=='vacuous' else f'${x}$' for x in v]
    return ' & '.join([f'${n}$',pow2(u),pow2(c)]+entries)+r' \\'

def paramrow(n):
    ell,d,counts,*_,stat=DATA[n]
    # Selectors are evaluated only for the case with u>1 here.
    p=failure(n,USERS,2**64,exponent=True)
    exps=[f'{d/10:.1f}',f'{stat/1000:.3f}',p]
    return ' & '.join([f'${x}$' for x in (n,15 if n==640 else 16,ell//64,ell)]+
                        ['$2^{-'+v+'}$' for v in exps])+r' \\'

if __name__=='__main__':
    rows=list(allrows())
    if '--check' in sys.argv:
        check_kappa()
        print(f'Equations (2) and (3) match the full bounds at table precision for {2*len(rows)} classical and {4*len(rows)} quantum entries.')
        print('Phase inequality and integer coefficients checked. At table budgets the increase over the original full bounds is below 0.003 bits.')
    data=io.StringIO()
    f=csv.writer(data,lineterminator='\n')
    f.writerow(['n','u','c','model','reduction','q_G2','q_F','Q','q_D','q_XOF','L',
                'CPA_multiplier','statistical_loss_bits','DLWE_loss_bits',
                'nf_DLWE_samples','nf_DLWE_advantage_threshold','statistical_PK_FAIL_upper',
                'DLWE_PK_FAIL_upper'])
    def pow2(v): return '1' if v==1 else '2^'+str(v.bit_length()-1)
    for n,u,c,*v in rows:
        prefix=[n,pow2(u),pow2(c)]
        assumptions=[n,'2^-33'] if u>1 else ['unused','unused']
        if u==1:
            rates=[f'2^-{DATA[n][1]/10:.1f}']*2
        else:
            rates=[f'2^-{DATA[n][-1]/1000:.3f}',f'2^-{failure(n,u,c,exponent=True)}']
        extra=assumptions+rates
        counts=[pow2(W),pow2(u*c)+' + 3*'+pow2(W)]
        f.writerow(prefix+['ROM','classical',pow2(W),pow2(W),'']+counts+['',1,*v[:2]]+extra)
        t=Q+W
        L=isqrt(2*t-1)+1
        base=prefix+['QROM']
        cap=['','','3*'+pow2(W)]+counts
        f.writerow(base+['one pass']+cap+['',pow2(2*t),*v[2:4]]+extra)
        f.writerow(base+['amplified']+cap+[L,4,*v[4:6]]+extra)
    print(data.getvalue(),end='')
    path=BASE/'FrodoKEM-bounds.csv'
    if '--write' in sys.argv: path.write_text(data.getvalue())
    elif path.exists(): assert data.getvalue()==path.read_text()
    if '--tex' in sys.argv:
        source=(BASE/'FrodoKEM-CCA-CPA-theorems.tex').read_text()
        # The CiC version uses math-mode numbers and aligns columns with spaces.
        lines = [' '.join(line.split()) for line in source.splitlines()]
        assert r'\newcommand{\vac}{\multicolumn{1}{c}{\textemdash}}' in lines
        assert [line for line in lines if line.startswith(('$640$ & ', '$976$ & ', '$1344$ & '))] == (
            [paramrow(n) for n in DATA] + [texrow(row) for row in rows])
        assert '2^{67}' in source and '12{,}148{,}002{,}000' in source
        assert r'\frac{(\qg + \qf + \qd + 3)\tau + \binom{\nuu}{2}}{|\Msp|}' in source
        assert r'\frac{\kappa \tau t^2 + \binom{\nuu}{2}}{|\Msp|}' in source
        assert r'whenever $N \le t^2$' in source
        assert r'If $N > t^2$, then Eq.~\eqref{eq:quantum} holds with the additional term $8\tau\sqrt{N}/|\Msp|$' in source
        for users in ('u', r'\nuu'):
            assert users + r'^2 \le t' not in source and users + r'^2\le t' not in source
            assert users + '^2 > t' not in source and users + '^2>t' not in source
        assert r'One pass & $2t$ & $32$ & $100$ \\' in lines
        assert r'Amplification & $4$ & $171$ & $400$ \\' in lines
        assert r't \ge 2^{26}' in source and r't < 2^{26}' in source
        print('The failure and main comparison tables agree with the TeX source.')

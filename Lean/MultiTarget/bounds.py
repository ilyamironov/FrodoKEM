"""Reproduce the probability bounds in FrodoKEM-CCA-CPA-theorems.pdf.

Run python3 -B bounds.py --check --tex to check the CSV, selected TeX
statements and tables, statistical certificates and older frequency calculation.
The computational rows use ShiftProfiles.targetBits. Run one_shift/check.py
separately for the numerical premises of the paper's one-shift argument.
The single-user table inputs are checked separately by FailureBounds.py.
Use --write to regenerate the CSV.
All probability upper bounds use integer and rational arithmetic.
"""
import argparse
import csv
import io
import re
import sys

if not __debug__:
    raise SystemExit("Checks require Python assertions. Remove -O and unset PYTHONOPTIMIZE.")

from functools import lru_cache
from pathlib import Path
from math import comb, isqrt
from fractions import Fraction as F
from decimal import Decimal as Dec, localcontext
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "GHS25/Correctness"))
from correctness import DATA, USERS, certificate
from selector import PARAMS, selector

PAPER = BASE / "FrodoKEM-CCA-CPA-theorems.tex"
CSV = BASE / "FrodoKEM-bounds.csv"
PROFILES = (BASE / "lean/ShiftProfiles.lean").read_text(encoding="utf-8")
LEVELS = (640, 976, 1344)
CASES = [(1,1), (1,2**64), (2**32,2**64)]
W = 1 << 64  # decapsulations in both models
Q = 3*W
def xof_cap(N): return N + 3*W
PREC = 640
GRID = 1 << PREC

def lean_row(source, definition, n):
    """Read one literal match arm. Reject missing or duplicate declarations."""
    _, tail = re.split(rf"^def {definition} ", source, flags=re.M)
    body = tail.split("\n\n", 1)[0]
    value, = re.findall(rf"\| \.l{n} +=> ([^|\n]+)", body)
    return value.strip()


def shift_target(n):
    value = lean_row(PROFILES, "targetBits", n)
    if not re.fullmatch(r"\d+\.\d{2}", value):
        raise ValueError(f"unexpected targetBits for profile {n}: {value!r}")
    return value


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

def failure(n,u,c):
    ell,d,*_,stat=DATA[n]
    one=exp_bound(100*d)
    if u==1: return one,one
    if u != USERS or c != W or xof_cap(u*c) > 2**96 + 3*2**64:
        raise ValueError("no one-shift target at these budgets")
    return exp_bound(stat), exp_bound(int(shift_target(n).replace('.',''))*10)


def check_coefficients(n):
    ell,d,counts,*_,stat=DATA[n]
    scale,fresh,stat_upper=certificate(n)
    assert fresh<=stat_upper and (stat_upper**1000 << stat) <= scale**1000
    sc,coef=selector(n)
    assert (coef**1000 << PARAMS[n][-1]) <= sc**1000
    # Regression check only. The frequency and one-shift tests have different
    # gap hypotheses even where they give the same printed failure exponent.
    one, worst = exp_bound(100*d), exp_bound(stat)
    b = xof_cap(USERS*W)
    C = max(correction(USERS,1<<(2*ell),b,one,worst,mode) for mode in (False,True))
    legacy = 2*exp_bound(PARAMS[n][-1])+C
    assert legacy < worst and bits(legacy) == shift_target(n)
    print(n,'statistical and legacy frequency checks passed',flush=True)

# Integer coefficients of the QROM bound, in table order.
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
    # Classical reduction. Retain the full formula above for comparison.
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
    # The quantum bound includes the digest term for every u. All table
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

def allrows(check=False):
    for n in LEVELS:
        if check: check_coefficients(n)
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
    p=shift_target(n)
    exps=[f'{d/10:.1f}',f'{stat/1000:.3f}',p]
    return ' & '.join([f'${x}$' for x in (n,15 if n==640 else 16,ell//64,ell)]+
                        ['$2^{-'+v+'}$' for v in exps])+r' \\'

def csv_text(rows):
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
            rates=[f'2^-{DATA[n][-1]/1000:.3f}',f'2^-{shift_target(n)}']
        extra=assumptions+rates
        counts=[pow2(W),pow2(u*c)+' + 3*'+pow2(W)]
        f.writerow(prefix+['ROM','classical',pow2(W),pow2(W),'']+counts+['',1,*v[:2]]+extra)
        t=Q+W
        L=isqrt(2*t-1)+1
        base=prefix+['QROM']
        cap=['','','3*'+pow2(W)]+counts
        f.writerow(base+['one pass']+cap+['',pow2(2*t),*v[2:4]]+extra)
        f.writerow(base+['amplified']+cap+[L,4,*v[4:6]]+extra)
    return data.getvalue()


def check_csv(path, expected):
    if path.read_text(encoding="utf-8") != expected:
        raise ValueError(f"{path.name}: table differs from the recomputed CSV")


# Deliberately narrow source comparisons for this paper. These do not interpret
# arbitrary TeX, verify the prose or inspect the rendered PDF.
def compact(s):
    return ''.join(s.split())


def expect(scope, text, name):
    if compact(text) not in scope:
        raise ValueError(f"{name}: missing or changed {text!r}")


def document(source):
    source = compact(re.sub(r"(?<!\\)%.*", "", source))
    preamble, body = source.split(r"\begin{document}")
    if body.count(r"\end{document}") != 1 or not body.endswith(r"\end{document}"):
        raise ValueError("expected one complete TeX document")
    for macro in (
        r"\newcommand{\nuu}{n_{\mathsf{u}}}", r"\newcommand{\ncc}{n_{\mathsf{c}}}",
        r"\newcommand{\qg}{q_{\Gt}}", r"\newcommand{\qf}{q_{\Fo}}", r"\newcommand{\qd}{q_{D}}",
        r"\newcommand{\qx}{q_{\mathrm{XOF}}}", r"\newcommand{\bkey}{b_{\mathsf{key}}}",
        r"\newcommand{\AdvCCA}[1]{\Adv_{\KEM}^{\INDCCA}(#1)}",
        r"\newcommand{\AdvCPA}[1]{\Adv_{\PKE}^{\INDCPA}(#1)}",
        r"\newcommand{\AdvCOR}[1]{\Adv_{\PKE}^{\CORCPA}(#1)}",
        r"\newcommand{\AdvDLWE}[1]{\Adv_{n,n,q,\chi}^{\NFDLWE}(#1)}",
        r"\newcommand{\vac}{\multicolumn{1}{c}{\textemdash}}",
    ):
        expect(preamble, macro, "preamble")
    expect(body, r"\label{app:one-shift}", "Appendix A")
    return body


def environments(body, kind):
    start = re.escape(r"\begin{" + kind + "}")
    end = re.escape(r"\end{" + kind + "}")
    return re.findall(start + "(.*?)" + end, body)


def labelled(body, kind, label):
    tag = r"\label{" + label + "}"
    matches = [item for item in environments(body, kind) if tag in item]
    if len(matches) != 1 or body.count(tag) != 1:
        raise ValueError(f"expected exactly one {kind} with label {label}")
    return matches[0]


def table(body, label, header, rows):
    block = labelled(body, "table", label)
    tabular, = environments(block, "tabular")
    # Ignore column spacing and separators between profile groups.
    _, contents = tabular.split(r"\toprule")
    actual_header, values = contents.split(r"\midrule", 1)
    if actual_header != compact(header):
        raise ValueError(f"{label}: changed column headings")
    if values.replace(r"\midrule", "") != compact("".join(rows)) + r"\bottomrule":
        raise ValueError(f"{label}: changed row, value or unit")
    return block.split(r"\end{tabular}")[1]


def check_failure_table(body):
    caption = table(body, "tab:failure", r"""
        $n$ & $D$ & $B$ & $\ell$ & \textbf{Single user} &
        \textbf{Statistical} & \textbf{Computational} \\
    """, [paramrow(n) for n in LEVELS])
    for item in (r"$\nuu = 2^{32}$", r"$\ncc = 2^{64}$", r"$\bkey = \qx$",
                 r"$\LT + \eta_0 + 2^\gamma d$",
                 r"$\AdvDLWE{\Dist} \le 1/(2\nuu) = 2^{-33}$"):
        expect(caption, item, "tab:failure")


def check_examples(body, rows):
    """Check the two worked examples against the same rows and budgets."""
    _, after = body.split(compact(r"\paragraph{A conditional example.}"))
    example, vacuous = after.split(compact(r"\paragraph{Vacuous bounds.}"))
    vacuous = vacuous.split(r"\label{sec:scope}", 1)[0]
    t = Q + W
    passes = 2 * (isqrt(2*t - 1) + 1) - 1
    if 2*t != 2**67 or USERS*W != 2**96 or not 24*10**9 < passes < 25*10**9:
        raise ValueError("unexpected budgets for the worked example")
    row, = [r for r in rows if r[:3] == (976, USERS, W)]
    once, amplified = row[6], row[8]  # DLWE columns
    for item in (r"FrodoKEM-976 with $2^{32}$ users and $2^{64}$ challenges per user",
                 r"$2^{67}\AdvCPA{\B_{\rm one}}+2^{-" + once + "}$",
                 r"CPA upper bound of $2^{-67}$",
                 r"$4\AdvCPA{\B_{\rm amp}}+2^{-" + amplified + "}$",
                 r"$2^{96}$ left-or-right queries", r"over $24$ billion monitor applications"):
        expect(example, item, "976 example")
    # With tau >= 1, the two guessing terms alone already exceed one.
    M = 1 << DATA[640][0]
    once_floor, amp_floor = (F(k*t*t, M) for k in KAPPA)
    decap_floor = F(KAPPA[0]*W*W, M)
    if M != 2**128 or min(once_floor, amp_floor, decap_floor) <= 1:
        raise ValueError("640 vacuity example")
    for item in (r"FrodoKEM-640, $|\Msp|=2^{128}$ and $t=2^{66}$", r"$\tau\ge1$",
                 r"$\kappa\tau t^2/|\Msp|$",
                 f"at least $ {once_floor} $ for one pass and $ {amp_floor} $ with amplification",
                 r"$Q=0$", rf"$ {KAPPA[0]}\qd^2/|\Msp|={decap_floor}$"):
        expect(vacuous, item, "640 example")


def check_tex(source, rows):
    body = document(source)
    # Check complete equation bodies, including the multipliers on both
    # adversary terms. A matching fraction elsewhere does not suffice.
    equations = {
        "tau": r"\tau := 1 + \frac{\binom{N}{2}}{2^{\lensalt}} = 1 + \frac{\binom{N}{2}}{|\Msp|^2}.",
        "classical": r"""\AdvCCA{\A} \le \AdvCPA{\B} + \qg\,\AdvCOR{\Sel}
            + \frac{(\qg + \qf + \qd + 3)\tau + \binom{\nuu}{2}}{|\Msp|}.""",
        "quantum": r"""\AdvCCA{\A} \le \lambda\,\AdvCPA{\B} + 16 Q^2\,\AdvCOR{\Sel}
            + \frac{\kappa \tau t^2 + \binom{\nuu}{2}}{|\Msp|}.""",
        "LT": r"""\LT :=
            \underbrace{\frac{\binom{\nuu}{2}\,B_{\mathrm{fresh}}}{|\Rsp|}}_{\text{repeated key seeds}}
            + \underbrace{\frac{\nuu\,B_{\mathrm{fresh}}}{|\Rsp|}\,f(\bkey)}_{\text{queries to }\Tkey}
            + \underbrace{\sqrt{\frac{\nuu\,\delta(1)}{|\Rsp|}}}_{\text{encryption table}}.""",
        "dchi": r"""\gamma := 1 - \frac{1}{\alpha}, \qquad
            J := \sum_{x : \chi(x) > 0} \rho(x)\left(\frac{\chi(x)\,w(x)}{\rho(x)}\right)^{\!\alpha},
            \qquad d := 64c\,\big(\nuu J^m\big)^{1/\alpha}.""",
        "failure": r"""\AdvCOR{\Sel}
            \le \min\!\left\{\delta(\nuu),\; \LT + \eta + d\left(1 + 2\nuu\,\AdvDLWE{\Dist}\right)^{\!\gamma}\right\}.""",
    }
    for name, formula in equations.items():
        label = "eq:" + name
        if labelled(body, "equation", label) != compact(formula) + r"\label{" + label + "}":
            raise ValueError(f"{label}: changed formula")
    theorem = labelled(body, "theorem", "thm:qrom")
    for phrase in (r"$t := Q + \qd$", r"$L := \max\{1, \lceil\sqrt{2t}\rceil\}$",
                   r"whenever $N \le t^2$",
                   r"If $N > t^2$, then Eq.~\eqref{eq:quantum} holds with the additional term $8\tau\sqrt{N}/|\Msp|$"):
        expect(theorem, phrase, "thm:qrom")
    if re.search(r"(?:\\nuu|u)\^2(?:\\le|>)t", theorem):
        raise ValueError("thm:qrom: unexpected user-count restriction")
    table(body, "tab:qrom-params", r"""
        \textbf{Reduction mode} & \textbf{CPA multiplier $\lambda$} &
        \textbf{$\kappa$ for $t \ge 2^{26}$} & \textbf{$\kappa$ for $t < 2^{26}$} \\
    """, [rf"One pass & $2t$ & $ {KAPPA[0]} $ & $ {SMALL_KAPPA[0]} $ \\",
          rf"Amplification & $4$ & $ {KAPPA[1]} $ & $ {SMALL_KAPPA[1]} $ \\"])
    check_failure_table(body)
    budget = body.split(r"\label{sec:concrete-fail}")[1].split(r"\begin{table}")[0]
    for item in (r"$w := 2^{64}$", r"$\qd = w$", r"$N = \nuu \ncc$",
                 r"$\qx = N + 3w$", r"$\bkey = \qx$", r"$\qg = \qf = w$",
                 r"$Q = 3w$", r"$t = Q + \qd = 4w = 2^{66}$",
                 r"\[ L = \lceil\sqrt{2t}\rceil = 12{,}148{,}002{,}000. \]",
                 r"$t \ge 2^{26}$", r"$N \le 2^{96} < t^2 = 2^{132}$",
                 r"$\kappa \in \{32, 171\}$", r"$\AdvDLWE{\Dist} \le 1/(2\nuu) = 2^{-33}$"):
        expect(budget, item, "query budgets")
    loss = body.split(r"\label{sec:concrete-loss}")[1].split(r"\begin{table}")[0]
    for item in (r"$2^{-x}$", r"\[ \AdvCCA{\A} \le \lambda\,\AdvCPA{\B} + 2^{-x}, \]",
                 r"$\lambda = 1$", r"$\lambda = 2t = 2^{67}$", r"$\lambda = 4$",
                 r"$2L - 1 = 24{,}296{,}003{,}999$", r"$\ge 1$"):
        expect(loss, item, "additive loss")
    caption = table(body, "tab:loss", r"""
        & & & \multicolumn{2}{c}{\textbf{Classical (ROM)}} &
        \multicolumn{2}{c}{\textbf{Quantum, one pass}} & \multicolumn{2}{c}{\textbf{Quantum, amplified}} \\
        \cmidrule(lr){4-5}\cmidrule(lr){6-7}\cmidrule(l){8-9}
        $n$ & $\nuu$ & $\ncc$ & \textbf{Stat.} & \textbf{DLWE} &
        \textbf{Stat.} & \textbf{DLWE} & \textbf{Stat.} & \textbf{DLWE} \\
    """, [texrow(row) for row in rows])
    for item in (r"Negative base-$2$ logarithm $x$", r"$\le 2^{-x}$",
                 r"rounded down to $0.01$ bits", r"$\qd = 2^{64}$",
                 r"$\qg = \qf = 2^{64}$", r"$Q = 3\cdot 2^{64}$",
                 r"$\lambda = 1$ classically", r"$\lambda = 2^{67}$ for one quantum pass",
                 r"$\lambda = 4$ with amplification"):
        expect(caption, item, "tab:loss")
    check_examples(body, rows)


def check_lean_rows(rows):
    """Compare literals in the declarations with the recomputed rows.

    This catches transcription errors. Only Lean checks the theorem types,
    their hypotheses, and the proofs.
    """
    def read(module):
        return (BASE / "lean" / (module + ".lean")).read_text(encoding="utf-8")

    def statement(source, name):
        _, tail = source.split("theorem " + name + " ")
        return compact(tail.split(":= by", 1)[0])

    classical = read("ClassicalComparison")
    quantum = read("EqualJoint")
    shift = statement(read("ShiftComparison"), "publicCCA_oneShift_bits")
    expect(compact(read("EqualRows")), """def row (P : Public.Mode → ℝ) (x y : ℝ) :=
        min (2^67 * P .once + (2:ℝ)^(-x))
            (4 * P (.amplified 12148002000 (by decide)) + (2:ℝ)^(-y))""", "EqualLimits.row")
    for n, u, _cap, cs, cd, qs, qd, amp_s, amp_d in rows:
        if u == 1:
            if not cs == cd == lean_row(classical, "single", n):
                raise ValueError(f"single-user classical row {n}")
        else:
            if (lean_row(classical, "worst", n) != f"({DATA[n][-1]/1000:.3f}, {cs})" or
                    lean_row(classical, "selected", n) != f"({shift_target(n)}, {cd})"):
                raise ValueError(f"multi-user classical row {n}")
        if n == 640:
            expect(statement(quantum, "joint640"),
                   "512 ≤ publicLoss μ p base u c (3*2^64) (2^64) 12148002000", "joint640")
            if [qs, qd, amp_s, amp_d] != ['vacuous'] * 4:
                raise ValueError("joint640: expected vacuous quantum losses")
        elif u == 1:
            joint = statement(quantum, f"jointSingle{n}")
            goal = compact(f"publicJointAdv μ base A c ≤ row cpa {qs} {amp_s}")
            if not joint.endswith(goal) or (qs, amp_s) != (qd, amp_d):
                raise ValueError(f"single-user quantum row {n}")
        else:
            joint = statement(quantum, f"joint{n}")
            expect(joint, f"publicWorst p u ≤ (2:ℝ)^(-({DATA[n][-1]/1000:.3f}:ℝ)) → "
                   f"publicJointAdv μ base A c ≤ row cpa {qs} {amp_s})", f"joint{n}")
            expect(joint, f"selected ≤ (2:ℝ)^(-({shift_target(n)}:ℝ)) → "
                   f"publicJointAdv μ base A c ≤ row cpa {qd} {amp_d})", f"joint{n}")
            expect(shift, f"p.level = .l{n} → publicJointAdv (Ω) base A (2^64) ≤ "
                   f"EqualLimits.row tests {qd} {amp_d})", "publicCCA_oneShift_bits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--tex", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.check and args.write:
        parser.error("run --write separately from --check")
    rows = list(allrows(args.check))
    if args.check:
        check_kappa()
        check_lean_rows(rows)
        print(f'Full and compact bounds agree at table precision for {2*len(rows)} classical and {4*len(rows)} quantum entries.')
        print('Phase inequality and integer coefficients checked. At table budgets the increase over the original full bounds is below 0.003 bits.')
        print('Computational inputs use ShiftProfiles.targetBits. Run one_shift/check.py for the separate one-shift premises.')
    data = csv_text(rows)
    if args.tex:
        check_tex(PAPER.read_text(encoding="utf-8"), rows)
    if args.write:
        CSV.write_text(data, encoding="utf-8")
    else:
        check_csv(CSV, data)
    print(data, end='')
    if args.tex:
        print('Selected TeX equations, budgets, multipliers, units, headings and table rows agree.')


if __name__ == '__main__':
    main()

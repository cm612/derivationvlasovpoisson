#!/usr/bin/env python3
"""Generate blueprint/lean/Certificates.lean from the exact ledgers (task 13a).
Runs check_isolated_proofs.py and enum_f109_f110.py with beta replaced by a symbolic affine form
beta in [7/10, 739/1000] (class Aff), records every `lt` row and writes one Lean theorem per row.
A row whose two sides do not depend on beta is proved by norm_num; otherwise the statement is
  forall beta, 7/10 <= beta -> beta <= 739/1000 -> lhs(beta) < rhs(beta)   (proved by linarith).
max/min of affine forms are resolved by the branch that is the same on the whole interval (an error is raised if it is not).
Usage: python3 gen_certificates.py   (writes blueprint/lean/Certificates.lean; exits 0 iff every row holds)."""
import re, sys, os, io, contextlib
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
LO, HI = F(7, 10), F(739, 1000)

class Branch(Exception): pass

class Aff:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = F(a); s.b = F(b)
    @staticmethod
    def co(x): return x if isinstance(x, Aff) else Aff(x)
    def val(s, x): return s.a + s.b * x
    def __add__(s, o):
        if isinstance(o, Piece): return NotImplemented
        o = Aff.co(o); return Aff(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o):
        if isinstance(o, Piece): return NotImplemented
        o = Aff.co(o); return Aff(s.a - o.a, s.b - o.b)
    def __rsub__(s, o):
        o = Aff.co(o); return Aff(o.a - s.a, o.b - s.b)
    def __neg__(s): return Aff(-s.a, -s.b)
    def __mul__(s, o):
        if isinstance(o, Piece): return NotImplemented
        if isinstance(o, Aff):
            if o.b == 0: o = o.a
            elif s.b == 0: return o * s.a
            else: raise Branch("nonlinear product")
        return Aff(s.a * o, s.b * o)
    __rmul__ = __mul__
    def __truediv__(s, o):
        if isinstance(o, Aff):
            if o.b != 0: raise Branch("division by affine")
            o = o.a
        return Aff(s.a / o, s.b / o)
    def sgn(s, o):
        d = s - Aff.co(o); d1, d2 = d.val(LO), d.val(HI)
        if d1 >= 0 and d2 >= 0: return 1 if (d1 > 0 or d2 > 0) else 0
        if d1 <= 0 and d2 <= 0: return -1
        raise Branch(f"order of {s} and {o} changes on the beta interval")
    def __lt__(s, o): return s.sgn(o) < 0
    def __gt__(s, o): return s.sgn(o) > 0
    def __le__(s, o): return s.sgn(o) <= 0
    def __ge__(s, o): return s.sgn(o) >= 0
    def __eq__(s, o): o = Aff.co(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __float__(s): return float(s.val(LO))
    def __format__(s, spec): return format(float(s), spec) if spec else str(s)
    def __str__(s): return "beta" if (s.a == 0 and s.b == 1) else (f"{s.a}+{s.b}*beta" if s.b else str(s.a))
    __repr__ = __str__

class Piece:
    """max (kind='max') or min (kind='min') of affine forms that cannot be resolved on the whole interval."""
    def __init__(s, kind, items): s.kind = kind; s.items = items
    def __add__(s, o):
        if isinstance(o, Piece):
            if o.kind != s.kind: raise Branch("sum of max and min")
            return Piece(s.kind, [x + y for x in s.items for y in o.items])
        return Piece(s.kind, [x + o for x in s.items])
    __radd__ = __add__
    def __neg__(s): return Piece('min' if s.kind == 'max' else 'max', [-x for x in s.items])
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        o = F(o)
        if o == 0: return Aff(0)
        if o > 0: return Piece(s.kind, [x * o for x in s.items])
        return Piece('min' if s.kind == 'max' else 'max', [x * o for x in s.items])
    __rmul__ = __mul__
    def __truediv__(s, o): return s * (1 / F(o))
    def __float__(s): return float(max(float(x) for x in s.items))
    def __format__(s, spec): return format(float(s), spec) if spec else str(s)
    def __lt__(s, o): raise Branch("comparison with unresolved max/min")
    __gt__ = __le__ = __ge__ = __lt__

def smart(kind, builtin):
    def f(*args, **kw):
        if len(args) == 1: args = tuple(args[0])
        if kw or not any(isinstance(x, (Aff, Piece)) for x in args):
            return builtin(args, **kw)
        items = []
        for x in args:
            if isinstance(x, Piece):
                if x.kind != kind: raise Branch("max of a min")
                items += x.items
            else: items.append(Aff.co(x))
        best = items[0]; ok_ = True
        for x in items[1:]:
            try:
                if (x > best) if kind == 'max' else (x < best): best = x
            except Branch: ok_ = False; break
        if ok_: return best
        uniq = []
        for x in items:
            if x not in uniq: uniq.append(x)
        return Piece(kind, uniq)
    return f
smax = smart('max', max); smin = smart('min', min)

BETA = Aff(0, 1)
rows = []          # (sec, tag, lhs, rhs, strict)
fails = []

def holds(a, b, strict):
    d = b - a
    return all((d.val(x) > 0) if strict else (d.val(x) >= 0) for x in (LO, HI))

def record(sec, tag, l, r, strict=True):
    # conjunctive sides: lhs max, rhs min (every branch); disjunctive sides: lhs min, rhs max (one branch that works on the whole interval)
    L = l.items if isinstance(l, Piece) and l.kind == 'max' else [l]
    Rr = r.items if isinstance(r, Piece) and r.kind == 'min' else [r]
    multi = len(L) * len(Rr) > 1
    k = 0
    for a in L:
        for b in Rr:
            k += 1
            suffix = f" [branch {k}]" if multi else ""
            alts_a = a.items if isinstance(a, Piece) else [Aff.co(a)]   # a is a 'min'
            alts_b = b.items if isinstance(b, Piece) else [Aff.co(b)]   # b is a 'max'
            choice = None
            for x in alts_a:
                for y in alts_b:
                    if holds(x, y, strict): choice = (x, y); break
                if choice: break
            if choice is None:
                choice = (alts_a[0], alts_b[0])
                for xx in (LO, HI):
                    v = (choice[1] - choice[0]).val(xx)
                    fails.append((sec, tag, xx, v))
            if len(alts_a) > 1 or len(alts_b) > 1: suffix += " [disjunct chosen]"
            rows.append((sec, tag + suffix, choice[0], choice[1], strict))

def patched(path, subs):
    s = open(path).read()
    for a, b in subs:
        s = re.sub(a, b, s)
    return s

def load_all():
    ns = {'__name__': 'ledger', 'BETA': BETA}
    src = patched(os.path.join(HERE, 'check_isolated_proofs.py'), [
        (r'betas=\(F\(7,10\),F\(739,1000\)\)', 'betas=(BETA,)'),
        (r'\(F\(7,10\),F\(739,1000\)\)', 'betas'), (r'\(F\(739,1000\),F\(7,10\)\)', 'betas'),
        (r'float\(beta\)', 'str(beta)'),
    ])
    exec(compile(src, 'check_isolated_proofs.py', 'exec'), ns)
    ns['max'] = smax; ns['min'] = smin
    ns['lt'] = lambda sec, tag, l, r: record(sec, re.sub(r'\s+', ' ', tag), l, r, True)
    with contextlib.redirect_stdout(io.StringIO()):
        for f in ['sec_F88', 'sec_F107', 'sec_F71', 'sec_F44', 'sec_F119', 'sec_F116', 'sec_F23', 'sec_F102',
                  'sec_M10', 'sec_F106b', 'sec_F97_F104', 'sec_F112']:
            ns[f]()
    ns2 = {'__name__': 'enumledger', 'BETA': BETA}
    src = patched(os.path.join(HERE, 'enum_f109_f110.py'), [
        (r'for beta in \(F\(739,1000\),F\(7,10\)\):', 'for beta in (BETA,BETA):'),
        (r'float\(beta\)', 'str(beta)'),
    ])
    exec(compile(src, 'enum_f109_f110.py', 'exec'), ns2)
    ns2['max'] = smax; ns2['min'] = smin
    ns2['lt'] = lambda tag, l, r, strict=True: record('F109F110', re.sub(r'\s+', ' ', tag), l, r, strict)
    with contextlib.redirect_stdout(io.StringIO()):
        ns2['run'](False)

def q(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
def lean_aff(a):
    if a.b == 0: return f"({q(a.a)} : ℚ)"
    parts = []
    if a.a != 0: parts.append(f"({q(a.a)})")
    parts.append(f"({q(a.b)}) * β")
    return "(" + " + ".join(parts) + " : ℚ)"
def slug(t):
    t = re.sub(r'\[[^\]]*\]', '', t) if len(t) > 90 else t
    t = re.sub(r'[^A-Za-z0-9]+', '_', t).strip('_')
    return t[:48].rstrip('_')

TABLE = [  # (symbol, Lean name, j, TeX line)
 ('p','p',100315,457),('tau','tau',-100194,457),('h','h',-260880,457),('d','d',-370559,457),('H','H',-173979,457),('W','W',-80276,457),
 ('W_r','Wr',-86549,459),('d_0','d0',-217305,459),('b','b',-391223,459),('h_0','h0',-217614,459),('d_s','ds',-130440,459),('b_s','bs',-304358,459),
 ('U_*','Ustar',-43635,461),('rho','rho',-565751,461),('R_f','Rf',-501919,461),('Y_f','Yf',-315000,461),('P','P',20069,461),('h_1','h1',-219583,461),
 ('d_1','d1',-390269,463),('sigma','sigma',-658567,463),('u_0','u0',-90253,463),("D'",'Dp',-350052,463)]

def main():
    load_all()
    out = []
    w = out.append
    w("""import Mathlib

/-!
# Part F, Level 0.6: scale certificates (GENERATED by `gen_certificates.py`; do not edit by hand)

Every power comparison `u ≪ v` of the exact ledgers (`check_isolated_proofs.py` and `enum_f109_f110.py`, rows of
`ISOLATED-PROOFS.md`) is one theorem here: the exponent of `N` (in the unit `η = 10⁻⁶` the exponents are the
rationals `j/10⁶` of the table of `Coulomb-739.tex` L455-464) of the left side is `<` that of the right side.
Where the exponents depend on `β` they are affine in `β` (L471-473 of the TeX); the statement is then for ALL `β` in
`[7/10, 739/1000]` and is proved by `linarith` from the two ends (`max`/`min` in the ledger are resolved by the
branch that is the same on the whole interval; the script fails otherwise).  Rows with `strict=False` in the ledger
(`F109F110`, price rows) are stated with `≤`.  Rows that do not involve `β` are closed by `norm_num`.
Names: `<section>_<row index>_<slug of the ledger tag>`; the full ledger tag is the docstring.
Complete proofs (no placeholders, no decision-procedure oracles); only Mathlib is imported.
-/

namespace PartF.Certificates

/-! ## The frozen table of `Coulomb-739.tex` -/

/-- The unit: `N^{jη}` with `η = 10⁻⁶` is stored as the exponent `j / 10⁶` (TeX L449: "Write each scale as `N^{jη}`"). -/
def expo (j : ℤ) : ℚ := (j : ℚ) / 1000000
""")
    for sym, nm, j, ln in TABLE:
        w(f"/-- `{sym} = N^{{{j}η}}` (TeX L{ln}). -/\ndef j_{nm} : ℤ := {j}")
    w("""
/-- `D = N^{-1/3}` (TeX L446). -/
def expo_D : ℚ := -1/3
/-- `ξ = η/100` (TeX L447). -/
def expo_xi : ℚ := expo 1 / 100
/-- `δ' = η` (TeX L447). -/
def expo_delta' : ℚ := expo 1
/-- `Δ = 4η` (TeX L447). -/
def expo_Delta : ℚ := 4 * expo 1
/-- `ν = 6η` (TeX L449). -/
def expo_nu : ℚ := 6 * expo 1
/-- `q = N^{-1}` (the charge `q = 1/N`); `ε = N^{-β}`, `s² = q/ε = N^{β-1}`, `M = q/ε² = N^{2β-1}`, `R = τ` (TeX L446-447). -/
def expo_q : ℚ := -1
def expo_eps (β : ℚ) : ℚ := -β
def expo_s2 (β : ℚ) : ℚ := expo_q - expo_eps β
def expo_M (β : ℚ) : ℚ := expo_q - 2 * expo_eps β
def expo_R : ℚ := expo (-100194)

/-- The paper's three examples (TeX L469): `N h d² ≪ 1`. -/
theorem table_N_h_d2 : 1 + expo j_h + 2 * expo j_d < 0 := by norm_num [expo, j_h, j_d]
/-- `p τ = N^{121η}` (TeX L469). -/
theorem table_p_tau : expo j_p + expo j_tau = 121 * expo 1 := by norm_num [expo, j_p, j_tau]
/-- `s² ≪ h`, for all `β` of the paper (TeX L469); the margin at `β = 739/1000` is `1.2e-4`. -/
theorem table_s2_lt_h : ∀ β : ℚ, β ≤ 739/1000 → expo_s2 β < expo j_h := by
  intro β hβ; norm_num [expo_s2, expo_eps, expo_q, expo, j_h]; linarith
/-- Consistency of the derived scales used in the ledgers: `p = N^{100315η}` is `100315/10⁶`, `R = τ`. -/
theorem table_R_eq_tau : expo_R = expo j_tau := by norm_num [expo_R, j_tau]

/-! ## Ledger rows -/
""")
    names = set()
    cur = None
    seen = {}
    idx = {}
    for sec, tag, l, r, strict in rows:
        key = (sec, tag, l, r, strict)
        if key in seen: continue
        seen[key] = 1
        if sec != cur:
            w(f"\n/-! ### {sec} -/\n"); cur = sec
        idx[sec] = idx.get(sec, 0) + 1
        nm = f"{re.sub(r'[^A-Za-z0-9]+', '_', sec)}_{idx[sec]:03d}_{slug(tag)}"
        assert nm not in names; names.add(nm)
        rel = "<" if strict else "≤"
        doc = tag.replace("-/", "- /")
        dep = (l.b != 0 or r.b != 0)
        w(f"/-- ledger row `{sec}`: {doc} (exponent comparison, `{'strict' if strict else 'non-strict'}`). -/")
        if dep:
            w(f"theorem {nm} : ∀ β : ℚ, 7/10 ≤ β → β ≤ 739/1000 →\n    {lean_aff(l)} {rel} {lean_aff(r)} := by\n  intro β h1 h2; linarith")
        else:
            w(f"theorem {nm} : {lean_aff(l)} {rel} {lean_aff(r)} := by norm_num")
    w(f"\nend PartF.Certificates\n")
    w(f"-- {len(names)} ledger theorems generated")
    path = os.path.join(HERE, 'blueprint', 'lean', 'Certificates.lean')
    open(path, 'w').write("\n".join(out))
    nb = sum(1 for k in seen)
    print(f"rows recorded {len(rows)}, distinct theorems {len(names)}, failing {len(fails)}")
    for f_ in fails[:10]: print("FAIL", f_)
    return 0 if not fails else 1

if __name__ == '__main__':
    sys.exit(main())

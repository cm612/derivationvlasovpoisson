"""Section 11 (Passages through the core, L12337-12561): exact rational checks.

Only exponents of N are checked (constants and logarithms suppressed).  The
checks are the scale conditions under which the F application of the fast
passage lemma (IV:lem:fast) and of the metric lemma (lem:metric) is legitimate,
and the exponent identities used inside the proof.  They are compared with the
frozen script Coulomb-739-check.py when the same condition occurs there.
Exit code 0 means every intended inequality holds with positive rational margin
at beta = 739/1000 and at beta = 7/10 and every identity holds exactly.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy

src = runpy.run_path(str(Path(__file__).resolve().parents[2] / 'Coulomb-739-check.py'))
u = F(1, 10**6)
eta = u                                   # eta = sigma_* = 10^-6
p = 100315 * u                            # confidence exponent pi
H = 173979 * u                            # old block length  N^-H
w = 80276 * u                             # bump width        W = N^-w
t = 160558 * u                            # macro length      T = N^-t (section 8)
Delta = 4 * eta                           # Delta = 4 eta  (Conclusion, L13071)
delta_prime = eta                         # delta' = eta
sigma_star = eta
D_stress = 10                             # D = 10 in the Conclusion
rows = []


def test(beta, name, lhs, rhs, key=None, eq=False, res=None):
    gap = rhs - lhs
    assert (gap == 0) if eq else (gap > 0), (beta, name, gap)
    status = "not identified"
    if key and res is not None and key in res:
        status = ("yes: " if res[key][1] == gap else "different margin: ") + key
    rows.append((11, "stress/fast", beta, name, "=" if eq else "<", gap, status))


for beta in (F(7, 10), F(739, 1000)):
    res = src['level'](beta, False)
    S = 1 - beta                          # s^2 = q/eps = N^-S for this beta
    s_exp = -S / 2                        # exponent of s
    lam_exp = 2 * s_exp + 2 * w           # lambda_W = s^2/W^2
    # --- scales on which Lemma IV:lem:fast is applied ---------------------------------
    Tstar_in = beta - H - w               # T_* = 2 H W / eps  (inner/old blocks)
    Tstar_mac = beta - t - w              # T_* with the macro horizon (section 8)
    test(beta, "T_* (blocks) below N^{1/2}", Tstar_in, F(1, 2), "stress time ceiling", res=res)
    test(beta, "T_* (macro) below N^{1/2}", Tstar_mac, F(1, 2))
    test(beta, "k below T_* (blocks)", p, Tstar_in, "stress removal times", res=res)
    test(beta, "k below T_* (macro)", p, Tstar_mac)
    # Part D hypothesis T <= N^{5/12} is NOT satisfied at F scales: print the (negative) gap
    gap_D = F(5, 12) - Tstar_in
    assert gap_D < 0, "if this fails the generalisation of 5/12 is unnecessary"
    rows.append((11, "stress/fast", beta, "D hypothesis T_*<=N^{5/12} (blocks): FAILS at F scales",
                 ">", -gap_D, "needs 5/12 -> 1/2"))
    # --- data hypothesis  k lambda <= N^-Delta ---------------------------------------
    test(beta, "k lambda_W <= N^-Delta", p + lam_exp, -Delta, "stress smallness", res=res)
    # --- loss: N^{sigma_*/2} L^C <= N^{delta'} < N^{Delta/2} ---------------------------
    test(beta, "fast passage loss sigma_*/2 < delta'", sigma_star / 2, delta_prime, "fast passage loss", res=res)
    test(beta, "continuation threshold delta' < Delta/2", delta_prime, Delta / 2, "stress continuation threshold", res=res)
    # --- exponent identities inside the proof of IV:lem:fast ---------------------------
    # internal force below N^-1:  F_H(r) <= ell N^{-(1-sigma_*)} <= ell N^{-1/2}
    test(beta, "F(r) at r<N^-1: -(1-sigma_*) <= -1/2", -(1 - sigma_star), -F(1, 2))
    # cost  ell^{3/2} k^{5/2} H T N^{-1/2} <= ell k^2 * (H sqrt(ell k)) * (T N^{-1/2})
    # exponents: (3/2) l + (5/2) k + HT - 1/2  versus  l + 2k  (H = H_speed scale, here the speed scale of the
    # lemma is >=1; the bound H sqrt(ell k) = sqrt(lambda k) <= 1 is exact, T N^{-1/2} <= 1 is the T hypothesis)
    test(beta, "sqrt(lambda k) <= 1", (p + lam_exp) / 2, 0)
    test(beta, "(T N^{-1/2}) with T=T_*(macro) <= 1", Tstar_mac - F(1, 2), 0)
    # tiny-shell loss in the frozen script: sqrt(k lambda) T_* / sqrt(N) << 1
    test(beta, "tiny shell: sqrt(k lambda) T_*/sqrt N", (p + lam_exp) / 2 + Tstar_in - F(1, 2), 0, "fast tiny-shell loss", res=res)
    # kappa terms: ell kappa k^2 H T <~ lambda k^2 with kappa = N^{-10(D+1)}, D=10, H T <= N^{2D}
    test(beta, "kappa terms: -10(D+1) + 2D < 0", -10 * (D_stress + 1) + 2 * D_stress, 0)
    # restriction |b| <= N^{D+2}: exp(-N^2)-type tail beats N^{2D} excursions per pair
    test(beta, "ball radius N^{4D+6} >= 2 N^{D+2}+N^{D}", D_stress + 2, 4 * D_stress + 6)
    # sum_j s_ij etc.: the rank bound needs 'n-th largest duration <= C/sqrt(ell n)'; the only exponent is
    # ell*k <= lambda*k, no scale condition
    test(beta, "ell k <= lambda k <= N^-Delta", p + lam_exp, 0)
    # dyadic scale range: H <= 8 N^D  (speed scales), L = log(2N): only O(L) scales
    # (no exponent)

print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for r in rows:
    print("\t".join(map(str, r)))
print("OK: %d records" % len(rows))

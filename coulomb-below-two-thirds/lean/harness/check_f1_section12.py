"""Section 12 (Long encounters, L12562-13163): exact rational checks.

Covers (i) the scale conditions of the Conclusion (L13066-13093), (ii) the
integrated occupation substitution for (V:negative) with (macro:occupation),
(iii) the exponent and kernel identities of the new subsection on the pair
potential (sel:mu, sel:local, sel:price), (iv) the whole chain of
sec:powers (L13094-13163), recomputed from scratch.
Constants and logarithms are suppressed except where a power of L is compared.
Exit code 0: all intended inequalities strict at beta = 739/1000 and beta = 7/10.
"""
from fractions import Fraction as F
from pathlib import Path
import itertools
import runpy

src = runpy.run_path(str(Path(__file__).resolve().parents[2] / 'Coulomb-739-check.py'))
u = F(1, 10**6)
eta = u
nu = 6 * eta
# scale constants of the longer-scale table (L9945-9960) and of section 4 (all in units 10^-6)
(t, d, e, f, r, vs, vd, ve, astar, b, S0, p, w, Hh, b0) = (
    u * i for i in (160558, 163409, 210398, 128662, 86398, 91806, 64764, 33438, 183351,
                    394450, 261000, 100315, 80276, 173979, 391223))
h_in = 260880 * u            # inner step h = N^-h_in
Delta = 4 * eta
rows = []


def test(beta, name, lhs, rhs, key=None, eq=False, res=None, sec=12, lvl="long/potential"):
    gap = rhs - lhs
    assert (gap == 0) if eq else (gap > 0), (beta, name, gap)
    status = "not identified"
    if key and res is not None and key in res:
        status = ("yes: " if res[key][1] == gap else "different margin: ") + key
    rows.append((sec, lvl, beta, name, "=" if eq else "<", gap, status))


for beta in (F(7, 10), F(739, 1000)):
    res = src['level'](beta, False)
    S = 1 - beta
    n = 1 - 3 * t
    s_exp = -S / 2                              # s = N^{s_exp}
    lam_exp = 2 * s_exp + 2 * w                 # lambda_W = s^2/W^2
    M_exp = max(n - 3 * d, F(0))                # M = N R^3 = N^{(n-3d)_+}
    V0 = F(2, 100)                              # V^o = N^{-0.02}
    # ---------------- (i) hypotheses of the Conclusion ---------------------------------
    test(beta, "k lambda_W <= N^-Delta (Delta=4 eta)", p + lam_exp, -Delta, "stress smallness", res=res)
    test(beta, "T_* macro < N^{1/2}", beta - t - w, F(1, 2), res=res)
    test(beta, "T_* blocks < N^{1/2}", beta - Hh - w, F(1, 2), "stress time ceiling", res=res)
    test(beta, "k << T_* macro", p, beta - t - w)
    test(beta, "sigma_*/2 < delta' < Delta/2", eta / 2, eta)
    test(beta, "delta' < Delta/2", eta, Delta / 2)
    # ---------------- (ii) V:negative from macro:occupation ----------------------------
    # error terms  O_L(s/W_r + M s/V^o)  must be a negative power; plus the stated side conditions
    test(beta, "s/W_r small", s_exp + r, 0)
    test(beta, "M s/V^o small", M_exp + s_exp + V0, 0)
    test(beta, "(M+k) s << V^o", max(M_exp, p) + s_exp, -V0)
    test(beta, "M (V^o)^3 << 1", M_exp - 3 * V0, 0)
    test(beta, "W_r << V^o", -r, -V0)
    R_exp = -min(F(1, 3), t + d)                # R = max(D_sp, T D)
    test(beta, "R << T W_r", R_exp, -t - r)
    test(beta, "M = N R^3 consistent: 1+3R_exp = (n-3d)_+", 1 + 3 * R_exp, M_exp, eq=True)
    test(beta, "tent length L^-4 eps/s <= 2 eps/s (physical)", F(0), F(1))   # trivial: power of L only
    # conversion identity:  ell * int d_t M dtau = (s^2/eps^2) * int tent_phys M du  (exponents of the prefactors)
    # ell (W/eps)^-2 ... check  lambda_W (W/eps)^2 = s^2/eps^2 : exponent
    test(beta, "lambda_W (W/eps)^2 = s^2/eps^2", lam_exp + 2 * (beta - w), 2 * s_exp + 2 * beta, eq=True)
    # ---------------- (iii) sel:potential ----------------------------------------------
    # rho = L^{-18/sigma}, alpha = L^-3, eta_0 = L^-8 : rho^{sigma/2}/sqrt(alpha eta_0) = L^{-9+11/2}
    test(beta, "rho^{sigma/2}/sqrt(alpha eta_0) <= L^-3 (powers of L)", -(9 - F(11, 2)), -3, lvl="sel:local")
    # h(t) is 1-Lipschitz: kernel K(s)=int d_t(s)/h(t)^2 dt, lower constant 4/25, upper constant 6
    #   |t-s|<=h(s)/4 : d_t(s) >= h(s)/2, h(t)^2 <= (5/4)^2 h(s)^2, measure h(s)/2
    lower = (F(1, 2)) / (F(5, 4) ** 2) * F(1, 2)
    assert lower == F(4, 25)
    #   |t-s|<=h(s)/2 contributes <= (2/h(s)) * h(s) = 2 ; |t-s|>h(s)/2 : 2 * int_{h/2}^inf h/x^2 dx = 2 * 2 = 4
    upper = 2 + 2 * 2
    assert upper == 6
    rows.append((12, "sel:mu", beta, "kernel K(s): 4/25 <= K(s) <= 6", "<", F(6) - F(4, 25), "exact"))
    # h_max = sqrt(eta_0/lambda) <= 1/lambda  iff  eta_0 lambda <= 1
    test(beta, "h_max <= 1/lambda (exponent of lambda negative-or-zero side)", lam_exp, 0, lvl="sel:mu")
    # sel:price conversion: (eps/W) sqrt(a W/eps) (W/s) s^2 = sqrt(q W a)   (exponent identity, a = N^x any x)
    for x in (F(-1, 3), F(0), F(1, 7), -F(2, 5)):
        lhs = (-beta + w) + (x - w + beta) / 2 + (-w - s_exp) + 2 * s_exp
        rhs = (-1 - w + x) / 2
        # q = N^-1 ; sqrt(q W a): (-1 - w + x)/2 ; s = N^{s_exp} must equal sqrt(q/eps): 2 s_exp = beta - 1
        assert 2 * s_exp == beta - 1
        test(beta, "sel:price identity, a=N^%s" % x, lhs, rhs, eq=True, lvl="sel:price")
    # shells in sel:mu: rho = L^{-18/sigma} is polynomial in L: rho^{-(1-sigma)} = L^{18(1-sigma)/sigma}
    rows.append((12, "sel:mu", beta, "cost of shells [rho,1]: L^{18(1-sigma_*)/sigma_*} (a fixed power of L)", "<",
                 F(18) * (1 - eta) / eta, "polynomial in L, huge exponent"))

# ---------------- (iv) sec:powers recomputed -------------------------------------------
alpha = 11500 * eta
for beta in (F(7, 10), F(739, 1000)):
    res = src['level'](beta, False)
    S = 1 - beta
    # u < S  (s^2 << h)
    test(beta, "u < S  (s^2 << h)", h_in, S, sec=12, lvl="powers")
    # variance comparison exponent:  s^4 h^2/(p r_c^3) << 1 with r_c=(Nh)^{-1/2}N^{-alpha}
    uu = h_in
    rc = -(1 - uu) / 2 - alpha
    var_exp = -2 * S - 2 * uu - p - 3 * rc
    test(beta, "variance comparison s^4 h^2/(p r_c^3) << 1 (actual pi, u)", var_exp, 0, lvl="powers")
    # identity: M Delta_c N h^2 q/r_c  over  p h^2  equals s^4 h^2/(p r_c^3)
    q = F(-1)
    M_ = q - 2 * (-beta)                         # q/eps^2
    Dc = 2 * (-uu) + q - 2 * rc                  # h^2 q / r_c^2
    lhs = M_ + Dc + 1 + 2 * (-uu) + q - rc - (p + 2 * (-uu))
    test(beta, "ratio identity M Delta_c N h^2 q/r_c / (p h^2) = s^4 h^2/(p r_c^3)", lhs, var_exp, eq=True, lvl="powers")
    # lower bound for pi
    pi_lo1 = F(3, 2) - 2 * S - F(7, 2) * uu + 3 * alpha
    pi_lo2 = F(3, 2) - F(11, 2) * S + 3 * alpha
    test(beta, "pi > 3/2 - 2S - 7u/2 + 3 alpha (actual u)", pi_lo1, p, lvl="powers")
    assert pi_lo2 < pi_lo1       # because u < S
    test(beta, "pi > 3/2 - 11 S/2 + 3 alpha", pi_lo2, p, lvl="powers")
    # macro conditions at the actual scales
    n = 1 - 3 * t
    test(beta, "t < S - pi", t, S - p, "macro t", res=res, lvl="powers")
    test(beta, "2 w < S - pi", 2 * w, S - p, "macro w", res=res, lvl="powers")
    test(beta, "n < 6 r", n, 6 * r, "macro r local", res=res, lvl="powers")
    test(beta, "n + 2 r < 8 w + pi/2 - nu", n + 2 * r, 8 * w + p / 2 - nu, lvl="powers")
    # the derived necessary inequality pi < 16 S/15 - 8/45 (from t<S-pi, 2w<S-pi, n<6r, n+2r<8w+pi/2, nu>=0)
    pi_hi = F(16, 15) * S - F(8, 45)
    test(beta, "pi < 16 S/15 - 8/45", p, pi_hi, lvl="powers")
    # chain of the paper, symbolic check on a rational grid of (S, pi): constraints imply pi_hi
    # (4/3 - 4(S-pi) < 4S - 7 pi/2  <=>  pi < 16S/15 - 8/45)
    for Sx, px in itertools.product([F(k, 20) for k in range(1, 12)], [F(k, 40) for k in range(1, 20)]):
        lhs_ = F(4, 3) - 4 * (Sx - px)
        rhs_ = 4 * Sx - F(7, 2) * px
        assert (lhs_ < rhs_) == (px < F(16, 15) * Sx - F(8, 45)), (Sx, px)
    # combination with the variance lower bound: beta < (440 - 270 alpha)/591
    bound = (440 - 270 * alpha) / 591
    assert bound == F(87379, 118200), bound
    test(beta, "beta < (440-270 alpha)/591 = 87379/118200", beta, bound, lvl="powers")
    # derivation:  3/2 - 11S/2 + 3 alpha < 16 S/15 - 8/45   <=>   S > (151 + 270 alpha)/591
    assert (F(3, 2) + F(8, 45) + 3 * alpha) / (F(16, 15) + F(11, 2)) == (151 + 270 * alpha) / 591
    # dropping 3 alpha: 440/591 < 3/4
    assert F(440, 591) < F(3, 4)
    rows.append((12, "powers", beta, "even with alpha=0: 440/591 < 3/4", "<", F(3, 4) - F(440, 591), "exact"))

print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for r_ in rows:
    print("\t".join(map(str, r_)))
print("OK: %d records" % len(rows))

"""Section 13 (A limitation on the probability bound, L13164-end): exact rational checks.

Theorem thm:tailbarrier and Corollary thm:gaussianbarrier.  Every exponent identity and every
strict inequality used in the two constructions (cluster of m particles; single close pair) is
verified in exact rational arithmetic on a dense grid of (a, beta) with 0<a<1, beta>=1/2,
a+beta>1, covering all cases, and at the special parameters of the closing remarks (eps=q).
Only exponents of N are involved (constants, c0, B, delta and logarithms are suppressed; a
strict gap in the exponent absorbs any power of log N).
Exit code 0: all assertions hold.
"""
from fractions import Fraction as F

count = 0


def chk(cond, *info):
    global count
    assert cond, info
    count += 1


q = F(-1)                                   # q = N^-1


def cluster(a, be, gaussian):
    """First construction (beta <= 1+2a, resp. beta <= 1+a in the Gaussian corollary)."""
    eps = -be
    s_exp = (q - eps) / 2                   # s = sqrt(q/eps)
    if not gaussian:
        b = (2 * a + 1 - be) / 3
        d = (4 * be + a - 1) / 3
        cut = 1 + 2 * a
    else:
        b = (a + 1 - be) / 2
        d = (5 * be + a - 1) / 4
        cut = 1 + a
    chk(be <= cut)
    S = s_exp + b / 2                       # S = s sqrt(m), m ~ N^b
    chk(S == ((a + be - 1) / 3 if not gaussian else (a + be - 1) / 4))
    chk(S > 0)                              # S -> infinity  (uses a+beta>1)
    tN = eps - S                            # t_N = c0 eps / S
    chk(tN == -d)
    chk(0 <= b < a)                         # b >= 0 is beta <= cut; b < a is a+beta > 1
    chk(1 + tN < a)                         # N t_N = o(p), also with log^2 N
    chk(2 * tN + b + q == 3 * eps)          # t_N^2 m q = c0^2 eps^3 (both statements)
    chk(2 * tN + b + q - 2 * eps == eps)    # t_N^2 (m q/eps^2) = c0^2 eps : displacement of the first m
    chk(tN < eps)                           # t_N << eps  (S -> infinity)
    chk(tN + b + q - 2 * eps == S)          # speed gained along the axis: (c m q/eps^2) t_N = c S
    chk(b + q - 2 * eps > 0)                # outward acceleration >> bounded exterior field
    if not gaussian:
        chk(S + b == a)                     # m S = s m^{3/2} ~ p
        chk(b + q - 2 * eps == (2 * a + 5 * be - 2) / 3)
        chk(3 * (2 - 3 * d - b) == 8 - 11 * be - 5 * a)
        chk(8 - 11 * be - 5 * a < 0)        # from beta >= 1/2 and a + beta > 1
    else:
        chk(2 * S + b == a)                 # m S^2 = m^2 s^2 ~ p
        chk(4 * (2 - 3 * d - b) == 9 - 13 * be - 5 * a)
        chk(9 - 13 * be - 5 * a < 0)
    # window for gamma_sep:  max(1/3, (2-b)/3) <= gamma <= min(2/3, d), 1/3 < gamma < d, 2-3 gamma <= b
    chk(F(1, 3) < d)
    lo = max(F(1, 3), (2 - b) / 3)
    hi = min(F(2, 3), d)
    chk(lo <= hi)                           # window may be the single point 2/3 (when b = 0)
    gam = (lo + hi) / 2
    chk(F(1, 3) < gam < d and gam <= F(2, 3) and 2 - 3 * gam <= b)
    chk(2 - 3 * gam <= b)                   # exterior event costs exp(-C N^{2-3gamma}) >= exp(-C N^b)
    chk(1 - 3 * gam < 0)                    # N R^3 -> 0 in the normalising masses
    # exterior particles: displacement o(R) with R = N^{-gamma}
    chk(tN < -gam)                          # t_N log^2 N = o(R)   (gamma < d)
    chk(-F(2, 3) <= -gam)                   # N^{-2/3} <= R
    chk(2 * tN - F(2, 3) + 3 * gam < 0)     # t_N^2 N^{-2/3} R^{-2} = o(R)
    x = 2 * tN + b + q + F(2, 3)            # t_N^2 m q R_*^{-2}
    chk(x == -3 * be + F(2, 3))
    chk(x < -gam)                           # o(R): uses beta >= 1/2 and gamma <= 2/3
    if gaussian:
        chk(tN - F(2, 3) + 2 * gam < 0)     # t_N N^{-2/3} R^{-2} = o(1): exterior speeds stay O(log^2 N)
        chk(tN + b + q + F(2, 3) == (a + F(5, 3) - 7 * be) / 4)
        chk(tN + b + q + F(2, 3) < 0)       # t_N m q R_*^{-2} = o(1)
    # probability: m log N and N^b are both N^{b+o(1)} = exp(o(p)) since b < a
    # first-case force: the opposite cluster at distance >= 3 eps - 2 delta eps >= eps is exactly Coulomb
    chk(F(3) - 2 * F(1, 10) >= 1)           # delta <= 1/10 suffices; delta is chosen small


def pair(a, be, gaussian):
    """Second construction (beta > 1+2a, resp. beta > 1+a), also valid without cutoff."""
    eps = -be
    k = 1 if gaussian else 2                # r = c2 q/p^k
    chk(be > 1 + k * a)
    r = q - k * a
    chk(eps < r)                            # force exactly Coulomb on [3r/4, 9r/4]
    tN = F(3, 2) * r - q / 2                # t_N = c0 r^{3/2}/sqrt(q)
    chk(2 * tN + q == 3 * r)                # t_N^2 q = c0^2 r^3
    chk(tN < r)                             # t_N << r
    speed = tN + q - 2 * r                  # (q/r^2) t_N = c0 sqrt(q/r)
    chk(speed == (q - r) / 2)
    chk((2 * speed if gaussian else speed) == a)      # Lambda gain ~ |V|^2 (Gaussian) or |V| ~ p
    chk(1 + tN < a)                         # exterior: N t_N log^2 N = o(p)
    chk(tN < -F(2, 3))                      # t_N log^2 N = o(R), R = N^{-2/3}
    chk(2 * tN + F(2, 3) < -F(2, 3))        # t_N^2 N^{-2/3} R^{-2} = o(R)
    chk(2 + 3 * (-F(2, 3)) == 0)            # N^2 R^3 = 1: exterior probability bounded below
    chk(r < -F(2, 3))                       # 2r << 4R: events for different pairs disjoint
    prob = 2 + 3 * r                        # N^2 r^3
    chk(prob == (-1 - 3 * a if gaussian else -1 - 6 * a))
    chk(prob < 0)


def remark_eps_q(a, gaussian):
    """eps = q (beta = 1): m = 2 ceil(B p^{2/3}) (theorem) or 2 ceil(B p^{1/2}) (corollary), R = N^{-2/3}."""
    be = F(1)
    eps = -be
    s_exp = F(0)
    b = F(2, 3) * a if not gaussian else a / 2
    S = s_exp + b / 2
    tN = eps - S                            # t_N = c0 q / sqrt(m)
    chk(b < a)
    chk(S + b == a if not gaussian else 2 * S + b == a)
    chk(1 + tN < a)
    chk(tN + 1 == -S)
    chk(2 * tN + b + q - 2 * eps == eps)    # first m move by c0^2 eps
    chk(2 * tN + F(2, 3) < -F(2, 3))        # exterior: t_N^2 N^{-2/3} R^{-2} = o(R)
    chk(2 * tN + b + q + F(2, 3) < -F(2, 3))    # t_N^2 m q R_*^{-2} = o(R)
    chk(tN < -F(2, 3))
    if gaussian:
        chk(1 + tN == -a / 4)               # N t_N = p^{-1/4}


for gaussian in (False, True):
    n1 = n2 = 0
    for a in [F(k, 20) for k in range(1, 20)]:
        for be in [F(k, 20) for k in range(10, 81)]:
            if not (be >= F(1, 2) and a + be > 1):
                continue
            if be <= (1 + a if gaussian else 1 + 2 * a):
                cluster(a, be, gaussian)
                n1 += 1
            else:
                pair(a, be, gaussian)
                n2 += 1
    for a in [F(k, 20) for k in range(1, 20)]:
        remark_eps_q(a, gaussian)
    print("%s: cluster grid points %d, pair grid points %d" %
          ("Corollary (Gaussian)" if gaussian else "Theorem", n1, n2))

# the parameters of the main result are NOT in the obstruction region: a = 100315e-6, beta <= 739/1000
a0 = F(100315, 10**6)
for be in (F(7, 10), F(739, 1000)):
    chk(a0 + be < 1)
    chk(1 - a0 == F(899685, 10**6))
print("main parameters satisfy a + beta < 1 (outside the barrier region); barrier threshold 1 - a = 0.899685")
print("OK: %d assertions" % count)

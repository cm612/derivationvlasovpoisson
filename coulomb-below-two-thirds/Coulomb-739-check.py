#!/usr/bin/env python3
"""Exact scale certificate for the repulsive Coulomb cutoff.

Run with Python 3.8+ and --verbose to show each comparison.
Only powers of N are checked. Constants and logarithms are suppressed.
A Power stores log_N of a monomial, using exact rational arithmetic.
"""
from fractions import Fraction as F
from typing import NamedTuple
import argparse


class Power(NamedTuple):
    exponent: F

    def __mul__(self, other):
        return Power(self.exponent + other.exponent)

    def __truediv__(self, other):
        return Power(self.exponent - other.exponent)

    def __pow__(self, n):
        if not isinstance(n, (int, F)):
            raise TypeError("Use exact powers")
        return Power(self.exponent * n)


def sqrt(x):
    return x ** F(1, 2)


def level(beta, outer):
    results = {}
    def check(label, left, relation, right):
        if label in results:
            raise ArithmeticError("duplicate test " + label)
        results[label] = (relation, right.exponent-left.exponent)
    def small(label, left, right):
        check(label, left, '<', right)
    def bound(label, left, right):
        check(label, left, '<=', right)
    def equal(label, left, right):
        check(label, left, '=', right)

    N = Power(F(1))
    one = N**0
    q = N**-1
    D = N**-F(1, 3)
    def scale(i):
        return N**F(i,100000)
    # All auxiliary exponents are constant throughout the interval.
    def power(j):
        return N**F(j,1000000)
    eps=N**(-beta)
    delta=F(1,1000000)
    nu=6*delta
    p=power(100315)
    tau=power(-100194)
    h=power(-260880)
    d=power(-370559)
    H=power(-173979)
    Wreg=power(-86549)
    W=power(-80276)
    d0=power(-217305)
    b=power(-391223)
    h0=power(-217614)
    ds=power(-130440)
    bs=power(-304358)
    Ustar=power(-43635)
    fine=power(-565751)
    RR=power(-501919)
    Y=power(-315000)
    h1=power(-219583)
    d1=power(-390269)
    P=power(20069)
    sig=power(-658567)
    u0=power(-90253)
    Dp=power(-350052)
    small("nested steps, inner", h, h1)
    small("nested steps, outer", h1, H)
    # The displacement, velocity and list parameters are powers of P.
    c=F(10722,10000)
    a=F(21413,10000)
    e=F(21473,10000)
    m=F(10752,10000)
    Cc,Ee,Aa,Ll=(P**f for f in (c,e,a,m))
    hin,din=h,d
    if outer:
        h,d=h1,d1
    sigma_star = delta_prime = delta
    Delta = 4*delta
    xi = delta/100
    k, R = p, tau

    s2, M = q/eps, q/eps**2
    s, lam = sqrt(s2), s2/W**2
    dplus, Bstar = (N*h)**-F(1,2), q/d**3
    omega = (h**5*q**2/(p*eps**6))**F(1,4)
    loss = N**delta_prime
    small("confidence gain", one, loss)
    small("polynomial position box", eps**-2, N**3)
    small("core exponent", N**sigma_star, sqrt(N))

    # Product tests and the primitive.  For the exterior force the operator
    # term is O(p) and the other three terms have strict gains.
    small("confidence grows", one, p)
    small("averaging confidence",one,p*tau)
    small("averaging window", tau, one)
    small("steps inside blocks", h, H)
    small("steps inside averaging window", h, tau)
    small("physical core below N^(-2/3)", eps, N**-F(2, 3))
    small("bias N eps^2", N*eps**2, one)
    small("p^2 D", p**2*D, one)
    small("p^2 s^2", p**2*s2, one)
    small("averaged GLZ square root", sqrt(p/tau), p)
    small("averaged GLZ operator", p*tau, p)
    small("averaged GLZ row", p**F(3, 2)*sqrt(q/tau), p)
    small("averaged GLZ supremum", p**2*s2/tau, p)
    small("exterior GLZ supremum", p**2*q/R**2, p)
    small("primitive omitted pairs", p**2*s2, p)
    small("primitive individual row", s2, h)
    small("averaged omitted rows", p*h/tau, p)
    small("smallest shell remainder", N**2*M*N**-5, p*h)
    small("derivative on time mesh", N**-10*N/eps**2, p)
    small("acceleration on speed mesh", N**-4/eps**2, one)

    # Instantaneous exterior estimates and dyadic time integrals.
    small("instantaneous bias", N*d**3, one)
    small("integrated bias", N*h*d**2, one)
    small("instantaneous Bernstein", p*q/d**2, one)
    small("Gram GLZ instantaneous", p*d, one)
    small("Gram GLZ integrated", p*h, one)
    small("Gram GLZ supremum", p**2*q, one)
    for case, factor in [("instantaneous", d), ("integrated", h),
                         ("trajectory", D)]:
        small("Gram GLZ variance, " + case, sqrt(p*factor), one)
        small("Gram GLZ row, " + case, p**F(3, 2)*sqrt(q*factor), one)
    small("truncated row squares instantaneous", p**3*q**2/d**4, one/d)
    small("truncated row squares integrated", p**3*q**2*h**2/d**4, h)
    r0 = D * p**F(1, 3)
    equal("far centred rows, variance", sqrt(p*q/r0), r0)
    equal("far centred rows, supremum", p*q/r0**2, r0)
    small("contact forest", N*h*d**2, one)
    small("core inside contact scale", eps, d)
    small("contacts, initial drift", h**2, d)
    if not outer: small("contacts, velocity change", h*s, d)

    equal("near pair mean count", N*h*dplus**2, one)
    small("physical radius below near radius", d, dplus)
    small("near radius below spacing", dplus, D)
    small("spacing below step", D, h)
    small("near radius vs force split", dplus, r0)
    small("force split below averaging radius", r0, R)
    bound("mixed price", N**3*h**3*q**2*d, h*sqrt(N*h**3))
    small("crossing price violations", N**3*h**4*q**2, p*(N**F(1,3)*h*W**F(2,3) if outer else one))
    small("self price violations", h, p)
    small("exclude slow core visits", h/p, q**2*h**3/eps**5)
    small("exterior comparison, absorption", h**4*Bstar**2, one)

    small("weighted row incidence", p*Bstar**2, N)
    equal("unrestricted exterior row squares", one/(h*dplus**2), N)
    equal("far comparison mean", h**2*sqrt(N*h), h*sqrt(N*h**3))
    eps0=eps
    if not outer:
        # Signed step comparison, replacing the "far comparison cost".
        rr=N**F(207,10000)
        w0=h*M
        dflat=d*N**(-F(8,1000))
        bflat=q/dflat**3
        small("signed flat scale",eps,dflat)
        small("signed flat abs",p*q/dflat**2,one)
        small("signed flat rows",p**3*q**2,dflat**3)
        small("signed flat retarded",p**3*q**2*h,dflat**4)
        small("signed flat maximum",N**F(1,3)*h*W**F(2,3)*w0*q/dflat**2,one)
        small("signed positive mixed",N*h**2*dflat,p)
        small("signed positive slack",sqrt(N*h**3),p*N**F(98,10000))
        small("signed maximum count",N*h**4*rr**4,p)
        small("signed maximum single",h*rr**4,p)
        small("signed force aggregate",h**3*bflat/eps,p)
        for label,L0 in [("h",h),("ds",ds)]:
            small("signed far displacement "+label,rr*h*L0,d)
            small("signed exterior matrix "+label,rr*h**3*Bstar*L0,eps)
        for label,L0 in [("time",h),("far",r0),("near",q/d**2)]:
            small("signed near displacement "+label,rr*h**2*L0,eps)
            small("signed far omitted "+label,h**2*Bstar*L0,one)
            small("signed remove "+label,N**F(1,3)*h*W**F(2,3)*w0*L0,one)
        small("signed repeated",h**2*q*Bstar/d**2,one)
        small("signed distinct",h*Bstar*sqrt(h/p),one)
        small("signed far matrix",h**3*sqrt(N*h)*bflat,p)
        small("signed missing",q*w0,one)
        small("signed gram",w0*h,p)
        small("signed mean shift",N*h**2*d**2,p)
        small("signed mean projection",h**2*sqrt(N*p),p)
        small("signed mean square",h**F(3,2),sqrt(p))
        small("signed mean sup",p*q*h**2/dflat**2,one)

        small("near comparison, omitted mean", N*q*h, sqrt(N*h))
        small("one below pointwise price", one, omega)
        for label, term in [("far",r0), ("near",q/d**2), ("time",h)]:
            small("near comparison cap, "+label, omega*term, one)
        small("score revised",sqrt(h/d),p)
        small("score squared row",p*q**2/d**4,one/d)
        for label, term in [("spatial", h*R),("far row", r0)]:
            small("score increments, "+label, h*sqrt(N*h)*term, p*h)
        # The final score pairing uses y = D p_+^(1/3), including the
        # contact multiplicity p_+/p on the inner grid.
        y_score = r0*(N**F(1,3)*h*W**F(2,3))**F(1,3)
        small("score increments, enlarged radius",sqrt(N*h)*y_score,p)

        eps=fine
        s2,M=q/eps,q/eps**2
        # Error weighted by future visits.
        small("base weighted incident", s2*tau, p*h)
        for label, term in [("far",r0),("near",q/d**2),("time",h),("matrix",(q/d**2 if outer else h*Bstar*ds)),("matrix time",h**2*Bstar)]:
            small("weighted mean "+label,N*h**2*term*tau**2,p)
            small("weighted incident "+label,N*h**2*term*s2*tau,p*h)
        small("weighted visits time scale", one, N*tau*h**2)
        small("backward quadratic remainder", M*tau*h**4, p*h)
        for label, A in [("near",q*h/d**2), ("far",h*r0)]:
            small("gradient cap, "+label, M*tau*A, h)
            small("mean gradient cap, "+label, tau**2*A, h)
        small("linear conditional variance, supremum", h*M*tau**3, p*h**2)
        small("linear conditional variance, mean", h*tau**4, p*h**2)
        small("repeated source, centring", h*tau**2, p*h)
        small("repeated source, lag integral", h, p*h)

        # Central intervals are cut out by Q_r >= N^(-xi/2).
        Qstar = tau**3/(p*eps)
        high = N**(xi/2)*tau**3/p
        low = eps**2/high
        tmin = N**(-xi)*p*eps**2/tau**4
        T0 = tmin/h
        mmax = N*tau*high**2
        small("central overhead", one, Qstar)
        small("lower endpoint", N**-5, low)
        small("lower endpoint vs core", low, eps)
        small("upper endpoint vs core", eps, high)
        small("upper endpoint", high, h)
        small("dense future", N**F(1,3)*h*W**F(2,3)*tau*high,h)
        small("dense future cap",tau*high,h)
        small("threshold vs remote impulse", q/h, tmin)
        small("marked edge squares", p*(q*h/d**2)**2, h)
        small("marked edge count", q*h/tmin**2, one)
        small("marked edge location", Qstar*(h/tau)**3, one)
        small("threshold loss", one, N**xi)
        small("near clip, projection bias",h*eps**2,tmin)
        small("near clip, self subtraction",h*q,tmin)
        small("near clip, sampled centring",p*q*h**2,tmin)
        small("far row, grid variance",one,N*h*T0**2)
        small("far row, grid maximum",one,N*h**2*T0)
        small("near row cap",h*d,tmin)
        small("threshold vs mean",p*q,T0)
        small("threshold averaging",tau**2*tmin,h)
        small("far row maximum cap",M*tau*p*q/h**2,one)
        small("far row variance cap",M*tau*sqrt(p*q/h),one)
        small("central extra variance",p*s2**2*mmax,p*h**2)
        small("threshold below unity",T0,one)
        for tag, factor in [("unity",one),("near balls",N*h**3)]:
            small("exceptional cells, work "+tag,factor*tau*high,h)
            for label, cap in [("near",q*h/d**2),("far",h*r0),("clipped",tmin)]:
                small("exceptional cells, gradient "+tag+" "+label,
                      factor*tau**2*cap,h)
        # The actual lag ell=min(1,r/v) is at least r/tau.
        # Test majorants at ell=r/tau. Increasing ell decreases
        # U/ell, U*m/ell, Q-based prices, and the alpha and beta bounds.
        # On either side of eps the listed gaps are affine in log_N(r).
        for name, r in [("minimum",N**-5), ("low",low), ("core",eps),
                        ("high",high), ("maximum",tau)]:
            a = eps if name in ("minimum","low","core") else r
            ell, m, U = r/tau, N*tau*r**2, q*r/a**2
            def at(label):
                return name+" shell, "+label
            bound(at("maximum work"), U, s2)
            bound(at("mean work"), U*m, tau**2)
            bound(at("gradient"), U/ell, M*tau)
            bound(at("mean gradient"), U*m/ell, tau**2)
            bound(at("Gram supremum"), (U/ell)**2*m, M*tau**3)
            bound(at("Gram mean"), (U*m/ell)**2, tau**4)
            bound(at("quadratic mean"), U*m/ell**2, tau**3/eps)
            if name != "core":
                small(at("noncentral quadratic"), h*U*m/ell**2, p*h)
            if name in ("minimum", "maximum"):
                continue
            Qr = tau**3*r/(p*a**2)
            kappa = N**(-xi)/Qr
            tc = kappa*ell
            alpha_c, qh_over_edges = q*h/ell**2, q*h/(ell*tc)
            bound(at("cutoff"), tmin, tc)
            bound(at("sparsity"), m, mmax)
            small(at("small row"), kappa, one)
            equal(at("impulse tail majorant identity"), N*U*m*alpha_c, p*h*Qr)
            for tag, term in [("cubic",kappa), 
                              ("overlap",(h/tau)**3), ("two edges",qh_over_edges)]:
                small(at(tag), N*U*m*alpha_c*term, p*h)
            small(at("conditional variance"), U**2*m*h/ell**2, p*h**2)
            small(at("incident bound"), p*U, p*h)

        eps=eps0
        s2,M=q/eps,q/eps**2
        # Group membership and three classes of regular particles.
        equal("exposure speed",P**4*W,one)
        small("group separation",Wreg,Ustar)
        small("group speed",Ustar,one)
        small("group width",bs,H*Ustar)
        small("intermediate speed",ds,Ustar/Ll)
        small("intermediate width",b*Aa,H*Ustar/Ll)
        small("primary threshold",s2/Ustar,d0)
        small("primary radius",H*d0,b)
        small("primary radius vs displacement",b,b*Ee)
        G=one
        small("broad gain",G**2*s,Ustar)
        small("broad population",G*s,one)
        small("broad total",k*s,one)
        small("broad radius",eps/s,D)
        small("single coverage",b*Ee,H*Ustar)
        small("broad separation",b*Ee,D)
        small("primary velocity",d0*Ee,s)
        small("primary group drift",H**2*d0*Ee,d0)
        small("primary group recurrence",s2*H/h0,d0)
        small("secondary drift",H*ds,bs)
        small("secondary speed separation",s,ds)
        small("secondary speed vs reference",ds,Wreg)
        small("secondary flight",bs,h0/Aa)
        small("medium velocity",d0*Ll,s)
        small("medium threshold",Ll,Aa)
        small("medium above first exposure",Cc,Ll)
        small("medium below last exposure",Ll,Ee)
        small("primary versus secondary",b*Ee,bs)
        small("medium radius",b*Ll,bs)
        small("secondary radius vs spacing",D,bs)
        small("relative drift",H**2*Ustar,ds)
        small("group test one",N*H**3*Wreg**6,one)
        Um=Ustar/Ll
        small("secondary edges",N*H*bs**2*Um**4,one)
        small("secondary shadow",N*H*bs**2*Ustar**4,Ll**2)
        small("shadow regular",N*h0*(b*Ll)**2*Ustar**3,one)
        small("shadow fixed",N*h0*b**2*Ustar,one)
        small("shadow volume",N*(b*Aa)**3*Ustar**3,one)
        small("shadow cross",s2/Um,H)
        small("shadow medium",s2/Um,d0*Ll)
        small("shadow duration",H,Um)
        small("shadow speed separation",b,h0*Um)
        small("shadow trajectory",H**3*Ustar,b*Ll)
        small("secondary mesh",bs,H*Um)
        small("dynamic threshold",Aa,Ee)
        small("dynamic tube",Aa,Ll**2)
        small("dynamic mixed cost",N*h0*(b*Aa)**2*N*H*b**2*Ustar**4,Aa)
        small("dynamic size",d0*Aa,ds)
        small("shadow projection",h1*s2/Um,d1)
        small("primary count",N*h0*b**2,one)
        for tag,rad,target,vel in [
                ("medium",b*Ll,b,Ustar),
                ("secondary",bs,b*Ll,Ustar/Ll)]:
            prob=N*H*target**2*vel**4
            small("trigger "+tag,prob,one)
            small("group volume "+tag,N*h0*rad**2*prob,one)
            small("group ball "+tag,N*rad**3*prob,one)
        small("secondary window",s2,h0)
        small("secondary initial impulse",s2/Ustar,H)
        small("secondary crossing work",s**3*ds,b)
        small("regular restart",s2*H,b)
        hs=N**-F(252,1000)
        small("floor length",hs,h0)
        small("floor impulse",s2,hs)
        small("floor count",N*hs**3*ds**2,one)
        small("first mixed visit",s2/Wreg,d0*Aa)
        small("flight vs block",h0/Aa,H*Wreg)
        small("ordinary velocity at entry",d0*Ee,H)
        small("stress threshold",N**nu*sqrt(k)*s,W)
        small("regular speed vs phase width",H,Wreg)
        small("core vs group",eps,b)
        small("occupation outside unit radius", N*eps**3, one)
        small("exterior force of the growing set", k*q/b**2, one)
        for name, term in [("ordinary radius",b),("slow radius",bs),
                           ("Bernstein maximum",p*q/b**2),
                           ("Bernstein variance",sqrt(p*q/b))]:
            small("pre-entry variation, "+name, H*term, d0)
        small("regular impulse, first visit", s2/Wreg, H)
        small("regular impulse, later visits", s2*H/h0, d0)
        small("exterior impulse in speed units", H/W, one)
        small("fast passage loss", N**(sigma_star/2), N**delta_prime)
        small("stress continuation threshold", N**delta_prime, N**(Delta/2))
        small("stress smallness", k*lam, N**(-Delta))
        small("fast tiny-shell loss", sqrt(k*lam)*(H*W/eps)/sqrt(N), one)
        small("scaled score derivative", eps/W, one)
        small("scaled score derivative over block", (eps/W)*(H*W/eps), one)
        small("stress continuation", loss*sqrt(k*lam), one)
        small("stress removal times", k, H*W/eps)
        small("stress time ceiling", H*W/eps, sqrt(N))
        small("signed work, transverse", loss*k**F(3,2)*W*s, k*W**2)
        small("signed work, radial", loss*k**2*s2, k*W**2)
        # Short lists for the two types of separated visits.
        bE=b*Ee
        small("upper threshold",Aa,Cc**2)
        small("final exposure",Cc**2,Ee)
        X=P**F(30,10000)
        small("sample",one,X)
        small("width",Ee*s2,d0*X)
        small("subdivision growth",X**3,Ee)
        small("impact single",q/(s2*b*Ustar),one)
        small("impact multiple",q*N*H*(b*Ee)**2,b*s2)
        small("demand",X**2*s2,d0)
        small("sampled list",N*k**2*b**4*(s2/d0)**2*Ee**4*X**4,p*H)
        small("sampled separator",b*Ee**3*X,H)
        small("sampled cover",b*Ee*X,H*Ustar)
        small("relative motion",H**3*Ustar,b)
        small("speed group",ds*Ee,Ustar)
        small("dynamic meshes",b*Ee**2,H*Ustar)
        small("time group",H*Ee,one)
        small("broad trigger",N*H*(b*Ee)**2*Ustar**4,one)
        small("secondary time separation",b*Ee**3,H)
        # Affine interpolation in the two thresholds.
        for g,v1,t1,v2,t2 in [
                (c,32434,30,30,25397),(e,29040,3425,7188,29216)]:
            V1,T1,V2,T2=(P**F(val,10000) for val in (v1,t1,v2,t2))
            G=P**g
            J=T2**F(1,3)/P**F(1,1000)
            small(f"narrow growth {g}",one,J)
            small(f"narrow slabs {g}",J**3,T2)
            small(f"narrow length {g}",eps*T2,s*H)
            small(f"narrow rate {g}",J*s,W)
            small(f"narrow coverage {g}",b*Ee*T2*J,H*W)
            intervals=H*Cc/G
            theta1=H/T1
            theta2=H/T2
            small(f"second aperture {g}",G**2,Cc**2*V2**3)
            small(f"forest mean {g}",N*k*s2*H**3*W**2,d0*V1**3*T2**2*Cc**2*J**2)
            for i,theta,lvl,cap in [
                    (1,theta1,Cc,V1),(2,theta2,P**g,V2)]:
                def slot(name,left,right):
                    small(f"{name} at exposure {g} slot {i}",left,right)
                slot("fast enough",W*cap,one)
                slot("duration",theta,H)
                slot("coverage",b*lvl,theta*W)
                slot("full coverage",bE,theta*W)
                slot("speed",one,cap)
                slot("width",theta*W*cap**2,one)
                slot("list length",k*s2*H*cap/(d0*lvl*theta),p)
            for i,x1 in enumerate((one,V1)):
                for j,x2 in enumerate((one,V2)):
                    m1=k*s2*H*x1/(d0*Cc*theta1)
                    m2=k*s2*H*x2/(d0*P**g*theta2)
                    small(f"capacity mean {g} {i} {j}",
                          N*m1*m2*theta1**3*theta2**3*W**4,
                          p*intervals**3*x1*x2*J**2)
        small("repeated partner count",N*H*b**2*s2,d0)
        small("displacement list length",s2*Ee**F(2,3),d0)
        small("displacement mean",N*k**2*b**4*(s2/d0)**2*Ee**6,p*H)
        # Mixed work for the unrestricted test and the two speed ranges.
        for tag,cut,rad,extra in [
            ("medium",Aa,b*sqrt(Aa),one),
            ("secondary",Aa,bs,one),
            ("unrestricted",Cc**2,b*Cc,one),
            ("restricted final",Cc**2,b*Cc,sqrt(V2))]:
            time=h0/cut
            ratio=time/rad
            def mixed(name,left,right):
                small("mixed "+tag+" "+name,left,right)
            mixed("radius",rad,time)
            mixed("trajectory",time,H*Wreg)
            mixed("velocity",ratio*W**F(3,2),one)
            mixed("drift",ds*ratio,one)
            mixed("pressure",k*ratio**2*sqrt(q*W/H),one)
            mixed("free derivative",time*ratio,one)
            mixed("reference acceleration",time,Wreg**2)
            mixed("angular derivative",
                  loss*sqrt(k)*W**2*s*ratio**3*time,H*extra)
            mixed("full interval cost",H*s2/time,d0*cut)
            mixed("first impulse",s2/Wreg,d0*cut)
        for name,g in [("initial",Cc),("final",Ee)]:
            cut=Cc**2
            small("low width "+name,b*g,b*sqrt(cut)*(P**F(30,10000) if name=="initial" else V2)**F(3,2))
            small("low cap "+name,b*g,h0/cut)
        small("distant restoration",p**2*q/b**2,p)
        small("large component comparison, distant terms", p**2*q/d**2, p)
        for name, term in [
            ("initial", s2), ("repeated", s2*h/h0), ("exterior", s*h),
            ("virial, first visit", s**3/W), ("virial, repeated", s**3*h/h0),
        ]:
            small("large component comparison, "+name, p*term/h, p)

        small("weak fluctuation remainder", p, sqrt(N))
        small("entropy per particle", p, N)
        small("instantaneous exterior at mean spacing", p*D, one)
        small("instantaneous truncated squares at mean spacing",
              p**3*q**2/D**4, one/D)

        equal("trajectory exterior bias", N*D**2, one/D)
        equal("trajectory exterior Cauchy-Schwarz", sqrt(N/D), N*D)
        equal("trajectory exterior single contribution", p*q/D**2, p*D)
        small("trajectory exterior row variance", sqrt(p*q/D), p*D)
        small("trajectory inner-force mean in incidence term", p*D, N*D)
        small("cutoff encounters per label", N*eps**2, one)
        small("small encounter radius vs contact", N**-F(1,2), d)
        small("omitted close pairs vs main term", p**2/h, N**2*eps**2)
        small("close visits, initial position term", N**-F(1,2), h)
        small("larger radius, speed-weighted occupancy", p**3, N**F(1,2))
        small("larger radius, bulk occupancy", p**2, N)

        small("core below fluctuation scale", eps, N**-F(1, 2))
        small("core, short-step impulse", h, s)
        equal("core, sum over visits", N**2*eps**2*s2, N*eps)
        small("core, velocity work", k**2*W*s/H, N*eps)
        small("core, spatial work", k**2*s2, N*eps)
        small("core, grouped terms", p, N*eps)
        small("flux, bounded-density terms", sqrt(p/N), D)
        small("flux, excess-density terms", (p/N)**F(4, 3)*(sqrt(N)*p)**F(2, 3), D**2)
        equal("flux, local averaging scale", N**F(3, 2)*p/N, sqrt(N)*p)
        equal("flux, two excess factors", (p/N)**F(4, 3)*(sqrt(N)*p)**F(2, 3), p**2/N)
        small("flux, weak error below fluctuations", p**2/N, one/sqrt(N))

        small("flux, excess gain", p**2/(N*D**2), one)
    if not outer: small("wide step drift", h*ds, d)
    small("regular precision at width", ds, W)
    small("wide step length", h, W)
    if not outer:
        eps=fine
        s2,M=q/eps,q/eps**2
        # The two cases for mu cover 1+h/h_c to fixed factors.
        small("weighted matrix, retained", Bstar*(h*tau)**F(3,2)*d/h, p*eps)
        small("weighted matrix, incidence", h*Bstar*M*tau*sqrt(h/p), one)
        for case, mu in [("narrow",one), ("wide",N**F(1,3)*h*W**F(2,3))]:
            def mucheck(label,left,right):
                small("contact "+case+", "+label,left,right)
            mucheck("omissions negligible",p*mu,N)
            mucheck("primitive shell",mu*s2,h)
            split=scale(-20000)
            mucheck("primitive small radii",mu*tau*split,h)
            mucheck("primitive large radii variance",mu*sqrt(p*q*tau),h)
            mucheck("primitive large radii maximum",mu*p*mu*q/split,h)
            mucheck("pair count physical",p**2*mu/h,N**2*eps0**2)
            mucheck("physical shell",mu/(N**F(28314,1000000))**F(2,3)*q/eps0,h)
            mucheck("regular speed",mu*ds,one)
            mucheck("regular displacement",mu*h,one)
            mucheck("primitive average",mu*h,tau)
            mucheck("weighted exterior, near",(q/d**2)*M*tau,one)
            mucheck("weighted exterior, far",h*M*tau,one)
            mucheck("pair count",p**2*mu/h,N**2*eps**2)
            mucheck("layer costs",mu*s,one)
            mucheck("distant virial",mu*R,one)
            mucheck("distant sup",mu*p*q/d**2,one)
            mucheck("distant at b",mu*p*q/b**2,one)
            mucheck("distant radius",mu*d,one)
            mucheck("omitted force, near",h*(q/d**2)**2*(p*mu)**2,one)
            mucheck("omitted force, far",h**3*(p*mu)**2,one)
            mucheck("score increments",sqrt(N*h)*D*(p*mu)**F(1,3),p)
            mucheck("mixed omissions",mu*Ustar,one)
            mucheck("tube pressure",mu*s2/h,one)
            mucheck("tiny gradient term",mu*M*tau*tmin,h)
            for tag, term in [("near",q/d**2),("far",r0)]:
                mucheck("coefficient "+tag,mu*q*term*p**2/tau**5,one)
                mucheck("mean gradient "+tag,mu*tau**2*term,one)
            mucheck("mean clip",mu*tau**2*tmin,h)
            for key,term in [
                ("large impulse",sqrt(h/p)),("threshold",tmin),
                ("near",h*q/d**2),("far",h*r0)]:
                mucheck("large shell derivative "+key,mu*q*tau*term/split**2,h)
                mucheck("large shell mean "+key,mu*tau**2*term,h)
            mucheck("central threshold large",mu*q*tau*tmin/high**2,h)
        # Partial rows at small radii and uniform caps for all lags.
        small("partial small shell",s2,h)
        small("partial small mean",tau*split,h)
        for label,term in [("near",h*q/d**2),("far",h*r0),("threshold",tmin)]:
            small("partial small derivative "+label,M*tau*term,h)
            small("partial small gradient "+label,tau**2*term,h)
        # For r>split the partial cap is checked by both narrow
        # large shell tests above. Narrow means mu=1.
        small("extra threshold",p*tmin**2,h)

    eps=eps0
    for tag,term in [("time",h),("near",q/d**2),("far",r0),("matrix",(q/d**2 if outer else h*Bstar*ds)),("matrix time",h**2*Bstar)]:
        if not outer: small("bootstrap "+tag,h**2*term,eps)
    if not outer:
        bound("aggregate bootstrap",h**3*Bstar/eps,sqrt(N*h**3))
    for name,mu in [("narrow",one),("wide",N**F(1,3)*h*W**F(2,3))]:
        small("force near "+name,h*(q/d**2)**2*(p*mu)**2,one)
        small("force far "+name,h**3*(p*mu)**2,one)
        small("bounded regular drift "+name,mu*ds,one)
        small("bounded regular time "+name,mu*h,one)
    # h_c=min(h,D W^(-2/3)); the contact radius is
    # max(d,h_c W). These two bounds give N h_c r_+^2 <= 1.
    bound("contact tube one",N*h*d**2,one)
    equal("contact tube two",N*(D*W**(-F(2,3)))**3*W**2,one)
    if not outer:
        small("matrix incidence absorption",h/d*sqrt(h/p),one)
        small("large shell separation",high,split)
        small("future far",p*q/T0**2,one)
        for tag,term in [("variance",sqrt(p*q)),("supremum",p*q/h),
                         ("cross",p*q),("square",(p*q)**2/h**3)]:
            small("future far "+tag,h*p*term/T0,one)
        for case,mu in [("narrow",one),("wide",N**F(1,3)*h*W**F(2,3))]:
            small("regular weighted "+case,mu*h*ds*M*tau,one)
            small("regular comparison "+case,mu*omega*h*ds,one)
            for tag,term in [("variance",sqrt(p*q/h)),("supremum",p*q/h**2)]:
                small("clip "+case+" "+tag,mu*M*tau*term,one)
        s2,M=q/eps,q/eps**2
        # Adaptive occupancy. These two scale functions are monotone
        # after division by the local budget: check both endpoint speeds.
        nu0=N**nu
        sup=W/nu0/sqrt(p)
        small("upper speed",s,sup)
        R0=nu0*p*sup**2/Wreg
        Rmax=nu0*R0
        small("adaptive cutoff",eps,H*Wreg)
        small("adaptive speed separation", Wreg,W)
        small("adaptive regular threshold", H,Wreg)
        small("adaptive stress separation",nu0**2*W,R0)
        small("adaptive speed range",(W/(Wreg))**3,sqrt(p))
        small("adaptive potential", p*q*nu0,H*Wreg**3)
        t=power(160558)
        md=power(163409)
        me=power(210398)
        mv=power(33438)
        ms=power(128662)
        vs=power(91806)
        mt=power(394450)
        mr=power(86398)
        ma=power(183351)
        vstep1=power(64764)
        small("ad mac",N**delta_prime*sqrt(k)*W*s,one/t)
        small("ad mac2",N**delta_prime*k*s2,one/t)
        small("ad mac3",H*t,one)
        S=N**(F(261,1000))
        n=N/t**3
        m=S/md
        m0=S/me
        w=one/W; wr=mr
        def mc(tag,x,y):small("macro "+tag,x,y)
        for tag,x,y in [
            ("t",t,S/k),("w",w**2,S/k),("d",t,md),
            ("e",md,me),("v",mv,w),
            ("early",n,me**2*m),("high",n,w**2*m**F(11,3)),
            ("low",n,w**3*m**3),("regular",wr,m),("second",n,ms**2*vs**4),
            ("secondary occupancy",n**2,md**2*ms**3*vs**4),("last",vs,m),
            ("s",ms**2,S),("v2",one,mv),
            ("s2",one,ms),("v3",one,vs),
            ("length",one,t)]:
            mc(tag,x,y)
        mc("minimum t",wr,t)
        mc("drift inverse",md,one/H)
        mc("drift index",one/H,me)
        mc("regular witness mesh",me,md*ms)
        mh=S*H
        mc("new late",wr,mh)
        mc("r>w",w,wr)
        mc("r<vs",wr,vs)
        mc("vs<f",vs,ms)
        mc("f<d",ms,md)
        mc("r<f",wr,ms)
        mc("v<m0",mv,m0)
        mc("r local",n,wr**6)
        mc("volume",n*wr**2*N**nu,w**8*sqrt(k))
        mc("size",wr*N**nu,w*sqrt(k))
        mc("force",k*q*t*wr**3*N**nu,one)
        mc("time",W/t/eps,sqrt(N))
        mc("radius",one,b*mt)
        mc("small radius",t*me,mt)
        mc("bias",me,mt*t)
        mc("force loss",me*k*q*mt**2,t)
        mc("force variance",me*sqrt(k*q*mt),t)
        mc("inflate",md,ma)
        mc("inflate max",ma,me)
        mc("regular relation",vs,m)
        mc("strong late",wr,m)
        C=mt/t/md
        A0=n/md**2
        rhoS=n/md**2/vs**4
        mc("mild speed",vs*sqrt(md/ms),t)
        mdg=md*N**F(19882,1000000)
        vdg=N**F(74185,1000000)
        mdgM=S/mdg
        mc("rescue gain",md,mdg)
        mc("rescue choice",mdg,ma)
        mc("rescue speed min",vstep1,vdg)
        mc("rescue speed max",mv,vdg)
        mc("rescue speed valid",vdg,mdgM)
        mc("rescue ref",vdg,w)

        mc("rescue mesh",me,md**2)
        ldg=n*k*(me/md)**3/(md**2*me**2*m)
        mc("rescue moderate",ldg*(md/ms)**2,md*H)
        mc("rescue phase",ldg*n,vdg**6)
        mc("rescue base",ldg,one)
        mc("rescue drift",ldg*n,mdg**2*mdgM)
        mc("rescue high",ldg*n,w**2*mdgM**F(11,3))
        mc("rescue low",ldg*n,w**3*mdgM**3)
        mc("rescue graph",n,ms**2*vdg**4)
        for tag,gain_cold in [("direct",(mdg/md)**2),("secondary",ms**2*vs**4/n),
                         ("third",ms**2*vdg**4/n)]:
            mc("rescue count "+tag,A0**2,m0*vdg**4*gain_cold)
        mc("rescue neighbour drift",A0*n,vdg**4*mdg**2*mdgM)
        mc("rescue neighbour high",A0*n,vdg**4*w**2*mdgM**F(11,3))
        mc("rescue neighbour low",A0*n,vdg**4*w**3*mdgM**3)
        for tag_,mm,aa,kk,jj,k0,dloc in [
          ("E",m0,ma,one,one,ma/mdg,mdg),
          ("U",mdgM,mdg,one,one,mdg/md,md),
          ("D",mh,md,one,one,one,md),
          ("F",mh,ms,rhoS,md/ms,one,md)]:
            C=mt/t/dloc
            A0=n/dloc**2
            def pulse(tag,x,y):small("pulse "+tag_+" "+tag,x,y)
            pulse("m",mm,k); pulse("d",mm,dloc); pulse("a",mm,aa)
            pulse("rare target",n*rhoS,aa**2*mm)
            pulse("rare",n*rhoS,ms*md*mm)
            pulse("C",k0,C);pulse("A",A0,mm*C**2)
            pulse("gain",A0*jj**2,mm**3)
            pulse("gain2",A0*(jj*k0)**3,mm**4)

            pulse("K",k0*jj,mm)
            for index,nd in enumerate([aa,dloc]):
                pulse("extra"+str(index),A0,mm*nd)
                pulse("extra2"+str(index),jj**3*A0,mm*nd**3)
            pulse("mean1",n*k*jj**2*kk,aa**4*mm**2)
            pulse("mean2",n*k*A0**2*kk,aa**4*mm**4)
        A0=n/md**2
        C=mt/t/md
        for i_,(p0,e1,v0) in enumerate([(md,md,vstep1),(me,me,mv)]):
            def bd(tag,x,y): small("step"+str(i_)+" "+tag,x,y)
            mm=S/e1
            bd("v0",one,v0)
            bd("w",v0,w)
            bd("gain",v0,mm)
            bd("late",n*k,p0**2*m*v0**3)
            vi=v0*N**F(8,1000) if i_==0 else mm/N**F(1,10000)
            bd("regular increment",v0,vi)
            bd("multiple",n**2,p0**2*md**2*m*vi**4)
            bd("regular gain",vi,mm)
            bd("regular speed",vi,vdg)
            bd("two",n*k*(e1/md)**3,w**2*p0**2*mm*m*(mm/v0)**F(8,3))
        mc("late vs secondary",m,ms)
        mc("late vs confidence",m,p)
        mc("secondary duration",ms,t)
        mc("secondary trigger",n,md**2*vs**4)
        mc("short time",s/t,H)
        mc("short pulse",s2*mr,H)
        mc("long duration",me,t*t*md)
        mc("narrow slabs",m**F(1,3)*sqrt(one/S),W)
        mc("slab length",eps*m*t,s)
        mr0=nu0*p*sup**2*mr
        mc("long cutoff",eps*t*mr,one)
        mc("long stress separation",nu0**2*W,mr0)
        mc("adaptive speed range",(W/(one/mr))**3,sqrt(p))
        # H/H_V increases only above R1. Check both endpoints and the switch.
        R1=nu0*W
        for tag,V,trunc in [("group",one/mr,one),("switch",R1,one),
                            ("maximum",mr0*nu0,mr0*nu0/R1)]:
            nth=V/(nu0*sup)*(trunc*R1)**2/(W*mr0)
            mc("adaptive occupancy "+tag,trunc,nth)
            mc("adaptive capacity "+tag,nth,p)
            mc("adaptive volume "+tag,n*V**6,nth*trunc**2)
        mc("high coverage",t*w*m**F(4,3),mt)
        mc("high early",n*k,md**2*S**2)
        mc("two-mesh d",vstep1,w)
        mc("two-mesh e",mv*me,w*md*(m0/mv)**F(4,3))
        mc("occupancy phase",t*wr,N**F(1,3))
        Vo=N**F(1,50)
        mc("co-moving phase",n,md**3*Vo**3)
        mc("co-moving speed",Vo,wr)
        mc("co-moving force",p*Vo,sqrt(S))
        mc("co-moving variation",n*Vo,md**3*sqrt(S))
        mc("co-moving stress",wr,sqrt(S))
        mc("occupancy speed",p,sqrt(S))
        mc("occupancy scale",eps,D*s)
        small("adaptive speed loss", one,nu0)
        equal("global speed", nu0*sqrt(k)*sup,W)
        # H/H_V increases only above R1. Check both endpoints and the switch.
        R1=nu0*W
        for tag,V,trunc in [("group",Wreg,one),("switch",R1,one),
                            ("maximum",R0*nu0,R0*nu0/R1)]:
            nth=V/(nu0*sup)*(trunc*R1)**2/(W*R0)
            small("adaptive occupancy "+tag,trunc,nth)
            small("adaptive capacity "+tag,nth,p)
            small("adaptive volume "+tag,N*H**3*V**6,nth*trunc**2)
        # Split the force to estimate its integral along the trajectories.
        rc = N**-F(31,50)
        small("trajectory core below rc",eps,rc)
        small("trajectory rc below occupancy",rc,N**-F(1,2))
        small("trajectory inner Bernstein",p**2*q/rc**2,N*D)
        small("trajectory small components",s*N**2*rc**2,N*D)
        small("trajectory fixed exceptional",k**3*s/H,N*D)
        small("trajectory exceptional regular",p**3*s/h,N*D)
        small("trajectory exceptional exterior",p**2,N*D)
        small("pointwise flux rate",p**2*M,N)

    eps=eps0
    s2,M=q/eps,q/eps**2
    rho=fine
    mu=N**F(1,3)*h*W**F(2,3)
    # This is the larger term in the multiplicity at both step sizes.
    bound("contact multiplicity",one,mu)
    A=N*tau*rho
    f=N*tau*RR**2
    gate=q*tau/RR**2
    J=q*rho/RR**2
    small("fine residual",eps,rho)
    small("fine spacing",rho,RR)
    small("candidate mean",f,one)
    small("heavy threshold",gate,one)
    small("jitter smooth",A*(rho/RR)**8,p*tau)
    small("jitter velocity",A*RR*N**F(90,1000),p*tau)
    small("jitter swap",A*RR/rho*tau**2*f*s2,p*tau**2)
    small("slow threshold fine",A*N**(-F(90,1000)*4),p*tau)
    w=W*N**-F(28314,1000000)
    hc=D*w**(-F(2,3))
    small("contact step",hc,hin)
    small("contact velocity",hc,w)
    small("contact sparse",N*hc*din**2,one)
    small("contact jump",loss*(W/w)**3,H/hc)
    small("contact action",k*sqrt(q*W/H),w**2)
    small("fine omits",s2,hc)
    small("inheritance",hin*H,d)
    small("outer truncation",N*h**3*hin,p)
    if outer:
        hm=h*N**-F(14200,1000000)
        small("aux length",hin,hm)
        small("aux speed",Dp,hm*u0)
        small("aux drift",hm**3,p*d**2)
        small("outer cumulative drift",h**3*hin,p*d**2*hm)
    rate=N**F(78393,1000000)
    small("boundary scale eps",eps*rate,RR)
    small("boundary scale h",h*rate,tau)
    small("boundary scale g",q*tau*rate,RR**2)
    small("boundary charge",N*RR**2,p*h*rate**2)
    small("fine displacement",sqrt(tau*h),p*h)
    frho=N*tau*rho**2
    small("crossing rare",N*tau**4*rho,p)
    small("fine future marker",N*tau**4*rho,p)
    small("local matrix",h**2*Bstar,one)
    small("local matrix partner",h*RR/d,p*h)
    Z=N**(delta/50)
    Yv=N**-F(281,1000)
    Uv=N**-F(10,1000)
    small("spatial floor",RR,Y)
    small("spatial ceiling",Y,Yv)
    small("velocity coverage",Yv,h*Uv)
    small("conditional drift",tau*RR,Uv)
    small("velocity flat",Uv,one)
    for tag,base in [("regular",tau**2*Y),("slow",tau**2*Yv*Uv**3),
                     ("offset",tau**2*RR),("mean",tau**2*q),("random",sqrt(p*q*tau**3)),
                     ("fixed",p*q*tau**2/Yv**2),("projected",p*q*tau/(Y*Uv))]:
        small("small velocity "+tag,Z**3*base,RR)
    speed=scale(-9000)
    # Allow O(1+N h^3 f) future participants in h-balls.
    for tag,inc in [("narrow",one),("wide",mu)]:
        small("omitted target charge "+tag,inc*N*h**3*frho*q/rho,h)
        small("omitted column "+tag,inc*M*tau*q*N*h*frho,one)
    small("guard projection",Z**3*gate,one)
    small("fourth guard",Z**4*tau**2,one)
    small("eighth guard",Z**8*q*tau**3,RR**2)
    small("jitter single",J*Z**3,tau)
    small("jitter single swap",J*RR/rho,tau)
    small("jitter variance loss",p*J*q/rho,tau)
    small("jitter cap",s2,tau)
    small("smooth multiplier",rho*Z**2,RR)
    small("jitter small drift",RR,tau*speed)
    small("jitter velocity threshold",rho,h*speed)
    small("jitter inner",RR,d)
    Dm=N**F(60,1000000)
    small("extra boundary",rho/RR,p)
    small("extra radius",Dm*h*q*tau/RR,dplus**2)
    fh=N*h*RR**2
    ramp=N**F(15295,1000000) if outer else one
    small("ramp scale",ramp*h,tau)
    small("ramp density",ramp*h*RR,rho)
    small("ramp current",ramp*fh,p*h)
    small("ramp omissions",mu*N*(ramp*h)**4*frho*q/rho,h*tau)
    small("ramp boundary",N*rho*ramp*q,p*RR)
    for key,amount in [("repeated",(ramp*h)**2),("extra",ramp*h/tau*gate*RR/dplus),("extra2",ramp*h/tau*gate*ramp*h/tau),("heavy",gate**4),
                       ("smooth",Z**16*(rho/RR)**8),("velocity",RR/speed),
                       ("swap",tau**2*RR/rho*f*fh*ramp)]:
        small("marker "+key,A*fh*ramp*amount,p*h)
    rm=N**F(60,1000000)
    small("multiplier uniform",(A if outer else A*h1/tau)*f*(Z**2*gate)**4/rm,p*h)
    small("multiplier three",(A if outer else A*h1/tau)*f*(Z**2*gate)**4*fh*rm**2*gate**2,p*h)
    small("multiplier repeated",(A if outer else A*h1/tau)*fh*rm**2*(Z**2*gate)**4,p*h)
    small("multiplier time",rm*RR,h*gate)
    small("multiplier speed",rm**5*(Z**2*gate)**3,one)
    small("multiplier direct",N*rho*rm*RR*gate*f*(Z**2*gate)**4,p*h)
    small("marker density",RR**3,rho)
    small("marker scale",speed*Z**2,one)
    small("signed density",RR**3,rho**2)
    small("tail mean",A*Z**16*tau**2*gate**3,p*tau)
    small("tail early",N*rho*Z**12*tau**2*gate**3,p)
    small("tail impulse",Z**16*tau**2*gate**3,one)
    small("marker variance",(tau if outer else h1)*fh,p*h**2*ramp)
    small("marker incidence",q/RR,h)
    small("past scale",h*q*tau/RR,d**2)
    small("past speed",RR/h,one)
    small("arbitrary derivative",mu*M*q*tau*N*tau*eps,h)
    small("arbitrary cap",mu*q*M,h)
    small("arbitrary absolute",mu*tau**3,h)
    small("arbitrary slow",N*tau*f*(Z**3*q*tau/RR)**2,one)
    small("omitted sparse",mu*M*tau*h*q/h**3,one)
    B=q/RR**2
    small("weighted derivative mean",RR*h,q/dplus)
    equal("annulus correction",h*dplus,sqrt(q*h))
    equal("annulus price",q/dplus,sqrt(q*h))
    small("annulus packing",N*dplus**3,one)
    small("mean row bias",h*d,sqrt(q*h))
    small("mean vs cap",sqrt(q*h),q/d)
    for name, mass in [("current",N*h),("transfer",N*tau**3)]:
        small("mass "+name,p*B,mass)
        for key,amt in [("bulk",mass),("atom",p*B/dplus**2)]:
            small("envelope "+name+key,p*mu*q*h*amt,sqrt(q*h)*mass)
        for key,amt in [("bulk",mass),("atom",p*B/dplus)]:
            small("variance "+name+key,p*mu*h*amt,mass)
        small("diagonal "+name,p*B*q*h/dplus**2,mass*q/dplus)
    if not outer:
        cr=dplus*N**F(-11500,1000000)
        cd=h**2*q/cr**2
        small("current cutoff lower",RR,cr)
        small("current cutoff upper",cr,d)
        small("current max",r0,q/cr**2)
        small("current shift",cd,rho)
        small("current speed",cd/h,speed)
        small("current omitted",N*h**3*cr,p*h)
        small("current frozen",N*h**3*RR,p*h)
        small("current frozen incidence",h*RR*M*q/cr**3,one)
        small("current variance",M*cd*N*h**2*q/cr,p*h**2)
        small("current mean score",N*h*rho*RR/speed,p*h)
        small("current mean smooth",N*h*rho*(rho/RR)**8,p*h)
        mass=N*h
        for key,amt in [("bulk",mass),("atom",p*B/cr**2)]:
            small("current envelope "+key,p*mu*q*h*amt,mass*q/cr)
        for key,amt in [("bulk",mass),("atom",p*B/cr)]:
            small("current replacement "+key,p*mu*q*h**2*mass*amt,(mass*q/cr)**2)
    # The multiplier uses the full interval also on inner steps.
    if not outer:small("transfer inner heavy",N*tau**4*sqrt(q*h)*h**2*Bstar,p*h)
    for tag,length in [("time",tau if outer else h1**2/tau)]:
        if outer and tag=="time": continue
        small("transfer exterior "+tag,N*tau**3*length*q/dplus,p*h)
        small("transfer near "+tag,N*tau**3*length*h*dplus,p*h)
    small("transfer degree",p*sqrt(h/p),N*h*dplus)
    small("transfer repeated suffix",N*tau**2*q*tau,p*h)
    small("transfer repeated past",N*tau**2*q*h**2/RR,p*h)
    small("transfer weighted variance",p*M**2,tau**3/eps**2)
    small("transfer matrix dense",tau*h**2*sqrt(h)*tau**F(5,2)/eps,p*h)
    small("sparse incidence",tau*h*M*sqrt(h/p),one)
    small("sparse mate",N*tau**2*h**3*dplus,p*h)
    small("sparse disjoint",N*tau**4*h**3*dplus,p*h)
    small("sparse repeated impulse",h**2*Bstar,tau**2)
    L0=N**F(20000,1000000)
    small("transfer middle tau",L0*tau**2,one)
    small("transfer middle degree",L0*frho,one)
    small("transfer middle deletion",mu*N*h**3*frho*L0*q/rho,h)
    for key,amt in [("near",q/d**2),("far",h)]:
        small("transfer shell omission "+key,M*tau**3*mu*amt,L0)
        small("transfer shell omission base "+key,tau**3*mu*amt,one)
    for key,a1 in [("time",h),("far",r0),("near",q/d**2),
                   ("matrix",(q/d**2 if outer else h*Bstar*ds)),("matrix time",h**2*Bstar)]:
        small("sparse deterministic "+key,N*tau**4*h**3*a1,p*h)
        small("sparse matrix deterministic "+key,h**3*Bstar*a1,sqrt(q*h))
        small("small displacement "+key,rm*h*a1,RR/tau)
        if not outer:small("sum marker "+key,A*fh*h*a1,p*RR)
    small("micro weighted boundary",h,p*h)
    small("micro repeated with matrix",tau**3,p*h)
    small("matched projection",N*rho**2,p)
    small("core speed omitted term",s2/(Wreg*H),one)
    small("velocity shifts",tau*RR,speed)
    small("short motion",RR,h*speed)
    small("weighted signed row loss",p*mu,N)
    small("pitch derivative",tau**2,p*h)
    small("fine boundary patch",N*RR**3*f,one)
    if outer:
        small("outer step vs regular velocity",h,ds)
        small("piecewise affine, total impulse",D*W**(-F(2,3))*H,d)
        small("piecewise affine, first visit",h*s2*Ll/Ustar,d)
        small("piecewise affine, repeated visits",h**2*s2/h0,d)
        small("piecewise affine, short windows",h**2*s2*ds/b,d)
        small('tiny local radius',d,din)
        small('tiny inner wide',D*W**(-F(2,3)),hin)
        small('tiny degree',N*h*Dp**2*u0**4,one)
        small('tiny speed bound',u0,one)
        small('tiny lower eps',eps,sig)
        small('tiny absorption',h*(p*mu*q/d**2)**2,one)
        small('tiny absorption h',h**3*(p*mu)**2,one)
        for tag,a1 in (("time",h),("near",q/d**2),("matrix",(q/d**2 if outer else h*Bstar*ds)),("matrix time",h**2*Bstar),("far",r0)):
            small("matrix residual "+tag,h**3*Bstar*a1,sqrt(q*h))
            small("tiny bigger "+tag,h**2*a1,sig)
            if tag not in ("time","far"):
                small("tiny bootstrap slow "+tag,h**2*a1*d/(h*u0),eps)
                small("tiny bootstrap distant "+tag,h**2*a1*(d/Dp)**2,eps)
        um=u0*N**F(27000,1000000)
        small("marker speed",um,one)
        mc0=ramp**2*A*fh*h/(p*RR)
        small("sum marker speed",mc0*q,h*d*um)
        small("sum marker far",mc0*D,one)
        small("sum marker far clip",p*D,h)
        small("sum marker omitted",mc0*p*mu*q,h**2)
        small("marker repeated charge",ramp**2*A*fh*h/tau*um**3,p*h)
        small("marker fourth charge",ramp**2*A*fh*h/tau*N*h*d**2*um**4,p*h)
        small("marker fourth degree",N*h*d**2*um**4,one)
        small("tiny bootstrap far",h**2*r0,eps)
        small("tiny bootstrap omitted",p*mu*q,eps)
        small("tiny cap",sig,d)
        small("tiny hball",N**2*h**4*sig**2,one)
        small("tiny violations",N**2*h*eps**2*u0**4,p)
        small("tiny violations triple",N**3*h**2*eps**2*u0**4*d**2,p)
        small("tiny Dp lower",d,Dp)
        small("tiny Dp upper",Dp,D)
        small("tiny speed",Dp,h*u0)
    if outer: signed_check(**{**globals(),**locals()})
    return results


def signed_check(*,N,p,mu,q,h,d,dplus,eps,M,tau,RR,rho,f,gate,Z,Bstar,r0,small,F,sqrt,one,**other):
    # Optional signed propagation correction for the outer grid only.
    # Replace outer transfer exterior time and outer transfer near time by this check.
    # Use after dense_matrix and both original multiplier constraints.
    loss=N**F(108759,1000000)
    cap=N**F(108819,1000000)
    r = dplus/loss
    A0 = sqrt(q*h)
    T = A0*cap
    Delta = tau*T
    target = A0/loss
    bulk = N*tau**3
    P = tau*bulk*A0
    B = q/RR**2
    fh = N*h*RR**2
    n = N*f
    def test(label,u,v):
        small("signed "+label,u,v)
    test("main",P/loss,p*h)
    test("interval",P*h/tau,p*h)
    test("cut",RR,r)
    test("near cap",p*sqrt(h/p),N*h*r)
    test("hats mean",h*RR,target)
    test("hats mean bias",h*q,target)
    test("repeat one",tau**2,bulk*target)
    test("repeat two",q/h,target)
    test("tail",A0**2,T*target)
    test("split far",p*h*cap**-2,N**-F(9,100))
    test("split max",p*q*h*N**F(18,100),T)
    test("tail pos",RR*T*N**F(9,100),target)
    test("approximate",T,N**(-F(9,100)))
    test("velocity",RR/tau,r/h)
    test("degree",p*B,bulk)
    for key,amt in [("bulk",bulk),("atom",B/r**2)]:
        test("envelope "+key,p*mu*q*h*amt,target*bulk)
    for key,amt in [("bulk",bulk*N**-F(18,100)),("atom",B/r)]:
        test("variance "+key,p*mu*h*amt*loss**2,bulk)
    test("incidence",p*B*q*h/r**2,bulk*target)
    test("matrix dense",tau*h**2*sqrt(h)*tau**F(5,2)/eps,p*h)
    gamma0=N**-F(1,100)
    Z0=q*h/(r*gamma0)
    test("matrix new tube",N**2*h*Z0**2*(Z0/r)**2,p)
    test("matrix new speed",Z0,r)
    test("matrix new",tau**4*gamma0*r/h**2,p*h)
    test("matrix new2",tau**3*gamma0,p*h)
    test("matrix count",p*q/r**3,N)
    for key,a1 in [("time",h),("far",r0),("near",q/d**2)]:
        test("matrix far "+key,tau**4*a1,p*h)
        test("matrix near "+key,tau**3*h**2*a1/r,p*h)
        test("matrix det "+key,h**3*a1,target)
    test("suff shift",Delta,rho)
    test("suff linear",P*tau*A0*gate/RR,p*h)
    test("envelope atom capacity",p,loss**2)
    test("suff marker",N*tau*Delta*fh*tau**2,p*h)
    test("suff time",N*tau*Delta*RR*tau,p*h)
    test("marker gain",B*Delta,h)
    test("small rate",T,one)
    test("degree B",p,n*tau**2*f)
    test("degree C",p,n*tau**2*gate)
    test("degree D",tau**2,gate)
    test("signed mean",P*(Z**2*rho/RR)**2,p*h)
    test("signed variance",M*Delta*P*gate/cap,p*h**2)
    w0=bulk*gate
    y0=N**-F(9,100)
    test("square root factor",tau**2,gate)
    test("removed atom",p*B*cap**2,w0)
    test("repeat bias",cap*q/h,A0)
    test("repeat average",cap*tau**2,w0*A0)
    test("far variance",sqrt(p*q*h**2/y0),A0)
    test("far cap",p*q*h/y0**2,A0)
    test("tube mass min",p*mu*cap*B,N*tau**5*f)
    test("tube mass 2",p*mu*cap**2*B,w0)
    test("tube variance",p*mu*cap**2*h*y0**2,one)
    test("tube incidence",p*mu*cap*A0*y0,one)
    test("tube time",cap*h,tau)
    test("tube repeat",cap*q,tau*gate*A0)
    test("signed cap",q/eps,h)
    test("shift prop",q/(eps*h)*P*Z**2*f,p*h)
    test("shift joint bulk",q/(eps*h)*P*RR/eps*tau**2*f,p*h)


def comparisons(beta):
    tests={}
    for outer in (False,True):
        prefix="outer " if outer else "inner "
        for title,item in level(beta,outer).items():
            tests[prefix+title]=item
    return tests


def verify(verbose=False):
    left=comparisons(F(7,10))
    right=comparisons(F(739,1000))
    strict=0
    failures=[]
    margins=[]
    for title,(relation,lo) in left.items():
        op,hi=right[title]
        if op!=relation:
            raise ArithmeticError("Inconsistent test "+title)
        if op=="<":
            strict+=1
            margins.append(min(lo,hi))
        if verbose:
            print(f"{title:48} {op:2} {lo!s:17} {hi!s}")
        if min(lo,hi)<0 or (op=="<" and min(lo,hi)==0) or (op=="=" and max(lo,hi)!=0):
            failures.append((title,op,lo,hi))
    if failures:
        raise ArithmeticError(failures)
    print(f"Passed {strict} strict power comparisons and {len(left)-strict} other tests.")
    print(f"Throughout 7/10 <= beta <= {F(739,1000)} every strict gap is at least {min(margins)*1000000} eta.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verbose",action="store_true")
    verify(parser.parse_args().verbose)

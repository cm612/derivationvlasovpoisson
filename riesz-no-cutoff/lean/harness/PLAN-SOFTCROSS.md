# L2: two-time asymptotic (eq:softcross), simplified proof (orchestrator)
Notation: r, r+h in [0,T0], 0<h<=1, K = rieszKernel 2, psi = velocityScore f, g = f r (density at time r), K^d = regularisedKernel 2 chi d.
Physical variables at time r: z=(x,v), z'=(x',w), measure g(z)g(z')dz dz' (= mu⊗mu transported by Phi r 0 × Phi r 0).
D = psi_r(z)-psi_r(z'), D' = psi_{r+h}(Phi_{r+h,r} z)-psi_{r+h}(Phi_{r+h,r} z'), X-X' = difference of the positions of Phi_{r+h,r}z, Phi_{r+h,r}z'.
raw(z,z')+raw(z',z) = <D, K^d(x-x')> (K^d odd).
x-x' = h y, Y = (X-X')/h, q = v-w; |Y-(y+q)| <= CE*h  (CE = 2 sup|E|).
I_r = landauCoefficient f r; D0 = psi_r(x,v)-psi_r(x,w).

X1 (abstract, layer cake). (Omega,P) sigma-finite, R1,R2 >= 0 measurable, 0<h, C>=0,
   P(R1<=a, R2<=b) <= C min(a^3, b^3, a^3 b^3/h^3) for all a,b>0. Then (lintegrals of R1^-2 R2^-2 = ofReal; value ⊤ or 0 at R=0 is irrelevant as {R=0} is null)
   (i)  ∫ R1^-2 R2^-2 1_{R1<=s}      <= 9 C s/h^2     (s>0)      [and by symmetry with R2<=s]
   (ii) ∫ R1^-2 R2^-2 1_{R1>=A}      <= 6 C /A        (A>0)
   (iii) ∫ R1^-2 R2^-2               <= 15 C/h        ((i) with s=h plus (ii) with A=h)
   Proof: R^-2 = ∫_{a>=R} 2a^-3 da, Tonelli.
   (i): P(R1<=min(a,s),R2<=b) <= C min(a,s)^3 min(1,b^3/h^3); ∫2b^-3 min(1,b^3/h^3)db = 3/h^2; ∫ 2a^-3 min(a,s)^3 da = 3s.
   (ii): only a>=A counts: ∫_{a>=A} 2a^-3 ∫ 2b^-3 min(a^3,b^3) db da = ∫_{a>=A} 2a^-3 * 3a da = 6/A.
X2 (free side). m0 = g(x,v)g(x,w) dx dv dw dy. With R1=|y|, R2=|y+q|, h=1 the hypothesis of X1 holds (C from the rapid decay of g).
   2 pi I_r = ∫ <D0,K(y)><D0,K(y+q)> dm0  (tensor integral L1 for q≠0, Fubini with X1(iii)),
   and the part outside G := {rho<|y|<1/rho, |y+q|>2rho} is <= C rho.
X3 (physical side). h*∫ <D,K^d(x-x')><D',K^d(X-X')> dg⊗dg ; X1 with R1=|x-x'|, R2=|X-X'| (hypothesis: ball/visit bounds svb_*).
   With x'=x-hy: the part on G (2d/h<=rho, CE*h<=rho) is ∫_G g(x,v)g(x-hy,w)<D,K(y)><D',K(Y)> dx dv dw dy; the part outside G is <= C rho
   (outside G: |x-x'|<=rho h, or |x-x'|>=h/rho, or |X-X'|<=3 rho h).
X4 (comparison on G). integrand difference <= C h rho^-5 (1+|x|)^-k(1+|v|)^-k(1+|w|)^-k (k large), volume of y <= C rho^-3: total C h rho^-8.
   Uses: psi_r bounded, Lipschitz; |K(a)-K(b)| <= C rho^-3|a-b| for |a|,|b|>=rho; g(x-hy,w)-g(x,w) small by gradient decay;
   (X4a) g(z)|psi_{r+h}(Phi z)-psi_r(z)| <= C h (1+|z|)^-k: f_{r+h}(Phi z)=f_r(z) gives grad f_r(z) = (DPhi)^T grad f_{r+h}(Phi z), and
   Phi_{r+h,r}-id has Lipschitz constant <= C h; no second derivative of f in time is needed.
X5 assembly: rho = max(h^{1/12}, 2d/h). If rho>=1/4 or CE*h>rho both sides are bounded (X1(iii), and I_r<=C). Else C(rho + h rho^-8) <= C(h^{1/12}+2d/h).
   Centring terms: bounded function times raw or bounded; raw has L1 norm <= C, so h*(cross terms) <= C h.

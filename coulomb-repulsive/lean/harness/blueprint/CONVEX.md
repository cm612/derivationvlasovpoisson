# D2a — X1–X5 positive pressure and finite-site convex transport (D35)

Lean statement source: RepulsiveChaos/Infra/Convex.lean. The chief approved the finite-site alternative; this blueprint supplies the mathematical inequalities without using Brenier, Alexandrov, or the general area formula as a hypothesis. Declarations OPEN. Dimension d means dimension of ambient Space d for X1–X3; for X4 ambient dimension D=d+1, d≥1. All volume subgradient sets compact when base compact.

## X1 support and allocation (~100+100+150+150+100 lines)

### supportSlopes_compact
For finite convex Lip1 φ, supporting slope at each x exists by separating epigraph from a point below it (or Hahn–Banach domination by directional derivative p(v)=lim_{h↓0}(φ(x+hv)−φ(x))/h, convexity makes slopes monotone, |p(v)|≤‖v‖, p sublinear; choose linear functional dominated by p, Riesz vector ξ). Then φ(y)−φ(x)≥p(y−x)≥ξ·(y−x). If ξ supports then t>0 along v yields ξ·v≤(φ(x+tv)−φ(x))/t≤‖v‖, hence |ξ|≤1. Set closed by intersection of closed halfspaces, compact by finite dimensionality. Support graph closed: if x_n→x, ξ_n→ξ and φ_n→φ uniformly on compact sets, pass support inequality for each fixed y (x_n lie in fixed compact). For compact S, graph restricted S×closed unit ball compact, projection gives slopeImage compact.
Nonvacuity φ=0; all constants independent φ and x; dimension any.

### atomic_support_volume
Given finitely many sites z_i and a_i≥0 summing 1. First merge coincident sites, ignore zero weights; at least one positive site (otherwise sum≠1). Distinct sites z_i with weights a_i>0; normalize uniform probability ν=volume restricted closed unit ball / finite positive volume. For b∈R^n set ψ_b(v)=max_i(⟨z_i,v⟩−b_i), F(b)=∫ψ_b dν+Σa_i b_i. Add common scalar t to all b, ψ decreases t and linear term increases t∑a=t, F invariant. Work on closed set min b_i=0 (b_i≥0 and one zero). Let Zmax=max_i‖z_i‖. On unit ball ψ_b≥−Zmax using index b_i=0, thus F≥−Zmax+a_min max_i b_i. Choose R>(F(0)+Zmax+1)/a_min, then F outside max b≤R exceeds F(0), compact finite box with min0 admits minimiser b*. Lipschitz dependence |ψ_b−ψ_b'|≤‖b−b'‖∞, continuity of F. By translation invariance b* is global minimiser over all b.
Cell C_i={v∈unit ball | z_i·v−b_i*≥all others}; ties lie in finite union affine hyperplanes because z_i distinct, zero volume, so almost every v unique winner. For almost every v derivative in b_i of max at b* equals −1_{C_i}(v) (gap to next finite maximum >0). Difference quotient bounded by1, DCT gives ∂_i F(b*)=a_i−ν(C_i)=0. Thus exact volume(C_i)=a_i volume(unit ball), cell nonempty for positive a_i.
Define φ(z)=max_{v∈unit ball}(z·v−ψ_b*(v)). Continuous max finite compact; convex sup affine and Lip1 from each affine slope v. For z_i, z_i·v−ψ≤b_i*, attain equality on C_i, so φ(z_i)=b_i*. For any v∈C_i, φ(z)≥z·v−ψ(v)=φ(z_i)+v·(z−z_i), hence v∈∂φ(z_i). Volume support≥a_i volume. For merged coincident site mass is total≥each a_i, zero weight conclusion automatic. No unknown measure transport.
Nonvacuity n≥1 with all mass at one site, explicit φ(z)=‖z−z0‖ works. Constants compact minimizer depend on a,z, final statement no uniform compact radius demanded.

## X2 density_support_volume (~150+150+150+130 lines)

Let g measurable bounded compact support nonnegative, mass m>0. Let ν=g/m dx. Choose dyadic cube partitions of a compact box containing support, with diameters h_n→0. Assign mass of each half-open cell to a chosen centre (discard zero); finite sums=1. For any closed ball S=closedBall(x,r) and interior smaller ball r−h_n, all cells meeting latter have centres in S, so ∑_{centres∈S}a_i≥ν(ball(x,r−h_n)). Boundary normal Lebesgue measure zero; even open increasing inner balls suffice, hence liminf≥ν(ball(x,r)).
Apply X1 for each finite atomic law. Subtract constants φ_n(0)=0, then |φ_n(x)|≤‖x‖ and Lip1. By Arzelà–Ascoli on each compact ball and diagonal subsequence, locally uniform convergence φ_n→φ, also convex Lip1 by passage to limits. Each cell subgradient ∂φ_n(z_i) compact; for distinct sites z_i,z_j, their intersection is contained in hyperplane ξ·(z_i−z_j)=φ_n(z_i)−φ_n(z_j) because both support inequalities reverse and imply equality. Such hyperplanes null. Therefore volume of finite union over centres in S is sum of volumes and at least volume(unit ball) Σ a_i. Union subset slopeImage φ_n S.
Let K=slopeImage φ S compact (proved X2). For ε>0, eventually slopeImage φ_n S⊆ {dist(ξ,K)<ε}. Otherwise select sequence ξ_n outside tube and x_n∈S with ξ_n∈∂φ_n(x_n); compact S and closed unit ball give subsequence x_n→x∈S, ξ_n→ξ. Closed graph under uniform convergence yields ξ∈∂φ(x)⊆K, contradiction dist≥ε. All images in unit ball, so ε neighbourhood finite volume; continuity from above on decreasing closed ε-neighbourhoods gives limsup volume(slopeImage φ_n S)≤volume K. Combining liminf mass and limsup volume gives exact desired lower bound for each fixed ball, for same limiting φ simultaneously (proof for arbitrary ball after φ construction, no uncountable probability intersection).
Nonvacuity bounded density indicator of unit ball. d fixed, g then φ, all x and r>0.

## X3 proximal Rademacher argument (~120+80+120+120+100+100+130 lines)

### prox_exists
For each y minimize F_y(x)=φ(x)+|x−y|²/2. Since |φ(x)−φ(0)|≤‖x‖, F_y→∞ as |x|→∞, continuous compact minimum; strict convexity quadratic gives uniqueness (if x≠x', F at midpoint < average via norm-square identity). At minimiser x, for any z and 0<h≤1 apply minimality to x+h(z−x), use convex upper bound φ(x+h(z−x))≤(1−h)φ(x)+hφ(z), expand quadratic:
0≤h[φ(z)−φ(x)−⟨y−x,z−x⟩]+h²‖z−x‖²/2.
Divide h then h↓0, hence y−x supports. Conversely support yields F_y(z)≥F_y(x)+‖z−x‖²/2, so minimiser iff support. Define P(y) by unique minimizer. Supporting slopes monotone: pair inequalities sum to ⟨ξ−ξ',x−x'⟩≥0. For x=P(y), x'=P(y'), this gives ‖x−x'‖²≤⟨y−y',x−x'⟩≤‖y−y'‖‖x−x'‖; divide unless zero. Lip1. P surjective since every x has support slope ξ, y=x+ξ.

### Exclude bad proximal images
By Mathlib LipschitzWith.ae_differentiableAt (Rademacher), φ and P differentiable a.e. Need image of nondiff set of P null even though P not differentiable there: elementary Lip null-image proof for equal dimension. Cover a null set by countably many cubes with total volumes arbitrarily small (use outer regularity open cover and dyadic cubes, disjoint interior decomposition, or Haar ball covering); diameter cube side l√d, its image inside ball of radius l√d about one image point, total volume ≤C_d sum l^d; let ε→0. d≥1; d=0 trivial. Equivalently use verified Lipschitz volume theorem if found, but do not apply the differentiable-on null-image lemma to nondifferentiability set. On set of differentiability points y with det DP(y)=0, use Mathlib addHaar_image_eq_zero_of_det_fderivWithin_eq_zero with derivative DP(y) restricted to that set (ambient HasFDerivAt implies HasFDerivWithinAt; no measurable derivative version needed by this theorem). Image null. Thus almost every x outside these two images and φ differentiable. Volume measurability of sets may be only outer; a.e. exclusion still valid.
For such x differentiability of φ implies unique support ξ=gradφ(x): divide both support secants ±tv and limit gives equality on all v; existence X1. y=x+ξ and P(y)=x; P differentiable at y and J=DP(y) invertible (det≠0 finite-dimensional). Need linear continuous inverse J^-1; use finite-dimensional linear equivalence from det criterion.

### First-order expansion of all subgradients and quadratic expansion
As x'→x, every ξ'∈∂φ(x') tends uniformly to ξ: otherwise sequence bounded in unit ball, subsequence tends to ξ''≠ξ contradict closed graph. Set y'=x'+ξ'→y, P(y')=x'. Differentiability:
x'−x=J(y'−y)+R(y'−y), ‖R‖≤o(1)‖y'−y‖.
For sufficiently close, ‖J^-1‖*o(1)≤1/2 so
‖y'−y‖≤2‖J^-1‖‖x'−x‖.
Then ξ'−ξ=(J^-1−Id)(x'−x)−J^-1 R, and remainder ≤2‖J^-1‖² o(1)‖x'−x‖. Denote H=J^-1−Id. This gives uniform ε–r0 statement across all nearby slopes. Monotonicity with ξ gives ⟨Hv,v⟩≥0 by x'=x+tv, t↓0.
Symmetry: on any oriented segment from a to b in small ball, φ∘segment is Lipschitz AC, at almost every parameter its derivative equals ⟨slope,b−a⟩ for *every* supporting slope by two one-sided difference inequalities. Thus path integral of ξ+H(z−x) differs from true increment by ≤ε radius*segment length, independent of choice of slope. Apply to four sides of parallelogram x,x+tv,x+t(v+w),x+tw,x. Sum true increments zero and constant ξ cancels. Linear field integral around loop =t²(⟨Hv,w⟩−⟨Hw,v⟩). Error ≤C(v,w) ε t², divide and ε→0, symmetry. Therefore self-adjoint PSD. On radial segment x+s(y−x), integrate derivative against ξ+sH(y−x) with error ≤ε s‖y−x‖²; exact constant integral ξ·(y−x)+1/2⟨H(y−x),y−x⟩, error ≤ε/2 ‖y−x‖². Gives subgradient_ae_expansion without invoking general Alexandrov.

### Local volume bound
Uniform first-order estimate implies for 0<r≤rε,
slopeImage φ closedBall(x,r) ⊆ ξ+r [H(closedBall(0,1))+ε closedBall(0,1)].
H ball compact, fattened closed sets decrease to it as ε↓0. Finite bounded volumes and continuity above ⇒ vol limiting H ball. If H invertible, linear change-of-variables gives vol(H ball)=|det H|vol(ball). If singular, H ball contained proper subspace hence volume zero (=det); prove by orthogonal basis rotation and Fubini, or derivative-zero image lemma. For requested tolerance η>0 choose ε so fattened volume≤(|det H|+η) vol(ball). Haar translation and scaling give desired bound for r. This proves slopeImage_volume_bound even singular, not dividing by det. Combine X2 lower measure on every ball with Lebesgue differentiation of g (open ball and boundary null) at a.e. x:
volume(unit ball)* (∫_{ball(x,r)}g/m)/volume(closedBall(x,r))≤|det H|+η.
Let r↓0, get |det H|≥volume(unit ball) g(x)/m. PSD yields det≥0. Use Lebesgue differentiation theorem for locally integrable g; check exact name in Mathlib MeasureTheory/Covering/Differentiation and Besicovitch; if density differentiation not directly available, prove bounded g via a.e. measurable-set density points (ae_tendsto_measure_inter_div) for all rational sublevels and simple bounded approximants, squeeze mean between rational thresholds and bound. We have bounded g by premise.
Nonvacuity φ=0 H=0, arbitrary finite dimension; all quantitative expansion eps before r, depends on a.e. point, no uniform radius across points. X3 lemma uses only convex Lip1, not smooth.

## X4 smoothing + determinant estimate (~130+120+150+100 lines)
Choose smooth radial nonnegative unit-mass compactly supported kernel η (e.g. normalization of exp(−1/(1−r²)) for r<1 zero outside; prove C∞ extension by vanishing all derivatives). φ_n=φ*η_{h_n}, h_n→0. Convolution with compact smooth kernel yields C∞, convexity and Lip1 by averaging; bounded Hess each n since ∫D²η_h=0 and |φ(x−z)−φ(x)|≤‖z‖. D²φ_h(x)=∫D²η_h(z)φ(x−z) dz. Insert X3 expansion at x: constant & linear terms integrate to zero by compact IBP, quadratic gives H (two IBPs); remainder sup on |z|≤h is o(h²), ∫|D²η_h|=h^-2 const, product o(1). Hence Hessian matrix converges a.e. to mapMatrix H.
For fixed d≥1 ambient n=d+1, M PSD measurable entries and integrable (stress convolution ensures latter). Constant B≥0 before φ: all smooth convex Lip1 with bounded Hess satisfy ∫tr(M Hess φ)≤B. Measurable nonnegative integrand. Choose bounded compactly supported g≥0 satisfying g≤(det M)^(1/d) and mass m>0; if zero mass trivial. X2,X3 give φ convex Lip1 and a.e. det H≥v_n g/m with v_n=volume(unit ball). Smooth approximants above satisfy action. Fatou:
B≥∫tr(M H)≥n∫(det M det H)^(1/n) ≥ n(v_n/m)^(1/n)∫g = n v_n^(1/n) m^(d/(d+1)).
Matrix AM-GM: for positive definite M use M^(1/2) H M^(1/2) PSD, trace sum eigenvalues, determinant product, AM-GM; for singular M or H either determinant zero and trace≥0 (sum positive eigenvalues of product conjugate), or take continuity M+εId, H+εId. Exponent n divide, algebra m≤C_d B^(1+1/d). For arbitrary M use g_j=1_{closedBall(0,j)} min(j,(det M)^(1/d)); measurable, bounded integrable compact support (no need continuous), increase a.e. to whole determinant power, apply bound all positive masses and monotone convergence. Conclusion finite ENNReal ofReal bound, no assumed determinant integrability. This completes D35 proof.
Nonvacuity M=0,B=0 or compact supported bounded PSD M and B finite if condition given, dimension d fixed before M,B; action test universal. Dependencies X1–X3 already independently stated; no external OT hypothesis.

## X5 matrix and grid infrastructure (~100+100+80+120+100+100+100 lines)
- det^(1/n) = inf_{Q SPD,det Q=1} tr(Q M)/n (AM-GM lower, for M SPD choose Q=(det M)^(1/n) M^-1; singular approximate M+εI and compare tr(QM)≤tr(Q(M+εI)), det tends0). Then root superadditive by inf of linear trace. Since exponent n/d≥1, (a+b)^(n/d)≥a^(n/d)+b^(n/d) for a,b≥0; proves determinant_superadditive. No issues det=0.
- cube_det_identity: h_i=(1,V_i) where V projected velocity. Block [[m, s^T],[s,ΣV_iV_i^T+S]], s=ΣV_i. Subtract row/column multiples or use triangular shear det1 to centre V_i at s/m; block det=m det[Σ(V_i−s/m)(V_i−s/m)^T+S]. Expand coordinatewise Σ_{i<j}(Vi−Vj)⊗²=mΣ Vi⊗²−s⊗²=m Σ centered⊗². m>0; empty cube excluded separately gives zero pressure.
- mixed_plane_minors expand trace product minus tr(AS) cancelling diagonal and pair off-diagonal terms using symmetry; no PSD needed algebra but PSD used in D12 other minor terms nonnegative.
- transverse_tensor_bound: choose orthonormal eigenbasis of symmetric PSD A (trace invariant), in this basis ||v−(v·n)n||=|v×n| for |n|=1. Cross norm ≤∑_{α≠β}|v_α n_β| by component formula. C-S in index i: ∑√a_i|v_α n_β|≤√(A_αα S_ββ). Sum six terms by C-S ≤√6 sqrt(trA trS−tr AS). Nonnegative radicand from sum.
- rankOne_sine: for v,w unit, w = c v+s e where e unit perpendicular to v if s>0, s=√(1−c²), in span basis matrix of vv^T−ww^T =[[s²,−cs],[-cs,−s²]]. Square exactly s² Id on span; zero on orthogonal complement. Thus norm≤s||u|| and equality for unit v. If s=0, w=±v, both zero operator, u=v.
- determinant_widths: width equals max dot−min dot since K compact nonempty. Map x↦(⟨row_i,x⟩)_i, image K inside box with side widths. If det=0 LHS0. Otherwise measure image=|det|volume K by linear Haar change of vars, box volume product widths, conclude.
- grid_translation_mass: for coordinate i, all x_j values span length≤R/4; when offset uniform in [0,R), a grid boundary cuts that range for at most its width of offsets modulo R (possibly two intervals, total length≤R/4). Good offset set per coord has length≥3R/4, product Lebesgue after Euclidean/pi coordinate equivalence yields (3R/4)^3≥R³/4. Floor half-open convention endpoint null; m≥1. This works for arbitrarily many points within diameter bound and fixed labels, used for pairs/triples.
Names source checked in pinned Mathlib: LipschitzWith.ae_differentiableAt, addHaar_image_eq_zero_of_det_fderivWithin_eq_zero, addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero, ae_tendsto_measure_inter_div, EuclideanSpace.single, LinearMap.det, Matrix.det, matrix determinant basics; verify #check and any additional spectral/compactness names before using. Nonvacuity X5 zero PSD, unit v=w, compact singleton K, grid identical x_j; constants dimension first, masses before test function.


## Exact Lean interfaces (D2a checkpoint)

### supportSlopes_compact

Nonvacuity / order: φ=0; no constants.

```lean
theorem supportSlopes_compact {d : ℕ} {φ : Space d → ℝ}
    (hφ : ConvexLip φ) (x : Space d) :
    (supportSlopes φ x).Nonempty ∧ IsCompact (supportSlopes φ x) ∧
      supportSlopes φ x ⊆ Metric.closedBall 0 1
```

### atomic_support_volume

Nonvacuity / order: d=n=1,z=0,a=1; φ after input.

```lean
theorem atomic_support_volume {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : ∑ i, a i = 1) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧
      ∀ i, ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1) ≤
        volume (supportSlopes φ (z i))
```

### slopeImage_compact

Nonvacuity / order: φ=0,S singleton; no constants.

```lean
theorem slopeImage_compact {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {S : Set (Space d)} (hS : IsCompact S) :
    IsCompact (slopeImage φ S)
```

### density_support_volume

Nonvacuity / order: g indicator unit ball; φ after g before x,r.

```lean
theorem density_support_volume {d : ℕ} (hd : 1 ≤ d) (g : Space d → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g volume)
    (hgb : ∃ B : ℝ, ∀ x, g x ≤ B) (hgc : HasCompactSupport g)
    (hm : 0 < ∫ x, g x) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧ ∀ x r, 0 < r →
      volume (Metric.closedBall (0 : Space d) 1) *
        ENNReal.ofReal ((∫ y in Metric.ball x r, g y) / (∫ y, g y)) ≤
      volume (slopeImage φ (Metric.closedBall x r))
```

### prox_exists

Nonvacuity / order: φ=0,P=id; P before y,x.

```lean
theorem prox_exists {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∃ P : Space d → Space d, LipschitzWith 1 P ∧
      ∀ y, y - P y ∈ supportSlopes φ (P y) ∧
        ∀ x, y-x ∈ supportSlopes φ x → x = P y
```

### subgradient_ae_expansion

Nonvacuity / order: φ=0,ξ=L=0; ξ,L before ε and r₀(ε).

```lean
theorem subgradient_ae_expansion {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
        supportSlopes φ x = {ξ} ∧ SelfAdjointNonneg L ∧
        (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
          ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
        ∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
          |φ y-φ x-inner ℝ ξ (y-x)-(1/2:ℝ)*inner ℝ (L (y-x)) (y-x)| ≤
            ε * ‖y-x‖^2
```

### slopeImage_volume_bound

Nonvacuity / order: φ=0,ξ=L=0; r₀ after ε before r.

```lean
theorem slopeImage_volume_bound {d : ℕ} (φ : Space d → ℝ) (x ξ : Space d)
    (L : Space d →L[ℝ] Space d) (hL : SelfAdjointNonneg L)
    (hexp : ∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
      ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) :
    ∀ ε > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      volume (slopeImage φ (Metric.closedBall x r)) ≤
        ENNReal.ofReal (|LinearMap.det L.toLinearMap| + ε) *
          volume (Metric.closedBall (0 : Space d) r)
```

### smooth_hessian_approx

Nonvacuity / order: φ=0 and zero sequence; sequence before a.e. x.

```lean
theorem smooth_hessian_approx {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∃ φn : ℕ → Space d → ℝ, (∀ n, AdmissibleTest (φn n)) ∧
      ∀ᵐ x ∂(volume : Measure (Space d)),
        ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
          SelfAdjointNonneg L ∧
          (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
            ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
          Tendsto (fun n => hessianMatrix (φn n) x) atTop (𝓝 (mapMatrix L))
```

### determinant_integrability

Nonvacuity / order: M=0,B=0; C only dimension before M,B.

```lean
theorem determinant_integrability (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ M : Space (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ,
      (∀ i j, Measurable (fun z => M z i j)) →
      (∀ i j, Integrable (fun z => M z i j) volume) →
      (∀ z, PSD (M z)) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ φ, AdmissibleTest φ →
        (∫ z, pairTrace (M z) (hessianMatrix φ z)) ≤ B) →
      (∫⁻ z, ENNReal.ofReal ((Matrix.det (M z)) ^ (1 / (d : ℝ)))) ≤
        ENNReal.ofReal (C * B^(1+1/(d:ℝ)))
```

### determinant_superadditive

Nonvacuity / order: M=A=0; no constants.

```lean
theorem determinant_superadditive {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hM : PSD M) (hA : PSD A) :
    M.det^(1/(d:ℝ)) + A.det^(1/(d:ℝ)) ≤ (M+A).det^(1/(d:ℝ))
```

### cube_det_identity

Nonvacuity / order: m=1,V=S=0; exact.

```lean
theorem cube_det_identity {d m : ℕ} (hm : 1 ≤ m) (V : Fin m → Space d)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.det
      ((∑ i, outerMatrix (spaceTimeVector 1 (V i))) +
        Matrix.of (fun (i j : Fin (d+1)) => Fin.cases (0 : ℝ) (fun a =>
          Fin.cases (0 : ℝ) (fun b => S a b) j) i)) =
    (m : ℝ) * Matrix.det
      ((m : ℝ)⁻¹ • (∑ i, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)) + S)
```

### mixed_plane_minors

Nonvacuity / order: A=S=0; exact.

```lean
theorem mixed_plane_minors (A S : Matrix (Fin 3) (Fin 3) ℝ) (hA : PSD A) (hS : PSD S) :
    (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i,
      (A i i * S j j + S i i * A j j - A i j*S j i-S i j*A j i)) =
      (∑ i, A i i) * (∑ j, S j j) - pairTrace A S
```

### transverse_tensor_bound

Nonvacuity / order: a=0,n fixed unit vectors; sqrt(6) universal.

```lean
theorem transverse_tensor_bound {m : ℕ} (v n : Fin m → Space 3)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : ∀ i, ‖n i‖ = 1) :
    let A := ∑ i, outerMatrix (v i)
    let S := ∑ i, a i • outerMatrix (n i)
    (∑ i, Real.sqrt (a i) * ‖v i - (inner ℝ (v i) (n i)) • n i‖) ≤
      Real.sqrt 6 * Real.sqrt ((∑ i, A i i)*(∑ j, S j j)-pairTrace A S)
```

### determinant_widths

Nonvacuity / order: K singleton, rows arbitrary; no constants.

```lean
theorem determinant_widths {d : ℕ} (K : Set (Space d)) (hK : IsCompact K)
    (_hK' : K.Nonempty) (y : Fin d → Space d) :
    ENNReal.ofReal |Matrix.det (fun i j => y i j : Matrix (Fin d) (Fin d) ℝ)| *
      volume K ≤ ENNReal.ofReal (∏ i, width K (y i))
```

### rankOne_sine

Nonvacuity / order: v=w=e₁; maximizing u=e₁; exact.

```lean
theorem rankOne_sine (v w : Space 3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∀ u : Space 3, ‖(inner ℝ v u) • v - (inner ℝ w u) • w‖ ≤
      sineAngle v w * ‖u‖) ∧
    (∃ u : Space 3, ‖u‖ = 1 ∧
      ‖(inner ℝ v u) • v - (inner ℝ w u) • w‖ = sineAngle v w)
```

### grid_translation_mass

Nonvacuity / order: All x_i=0,R>0; fixed fraction before data.

```lean
theorem grid_translation_mass (R : ℝ) (hR : 0 < R) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin m → Space 3)
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ R/4) :
    volume {y : Space 3 | (∀ i, 0 ≤ y i ∧ y i < R) ∧
      ∀ i j, cubeIndex R y (x i) = cubeIndex R y (x j)} ≥
      ENNReal.ofReal (R^3/4)
```

### atomicDual_minimizer

Nonvacuity / order: n=1,a=1; b after z,a.

```lean
theorem atomicDual_minimizer {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hm : ∑ i, a i = 1) :
    ∃ b : Fin n → ℝ, ∀ b', atomicDual z a b ≤ atomicDual z a b'
```

### winningCell_mass

Nonvacuity / order: n=1,a=1,b=0; exact mass.

```lean
theorem winningCell_mass {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (hz : Function.Injective z) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hm : ∑ i, a i = 1)
    (hb : ∀ b', atomicDual z a b ≤ atomicDual z a b') :
    ∀ i, volume (winningCell z b i) =
      ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1)
```

### slopeImage_limit

Nonvacuity / order: φn=φ=0,S singleton; eventual index after ε before ξ.

```lean
theorem slopeImage_limit {d : ℕ} (φn : ℕ → Space d → ℝ) (φ : Space d → ℝ)
    (hn : ∀ n, ConvexLip (φn n)) (hφ : ConvexLip φ)
    (hlim : ∀ R : ℝ, TendstoUniformlyOn φn φ atTop (Metric.closedBall 0 R))
    (S : Set (Space d)) (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ slopeImage (φn n) S,
      ∃ ζ ∈ slopeImage φ S, ‖ξ-ζ‖ ≤ ε
```

### proximal_regular_ae

Nonvacuity / order: φ=0,P=id; no constants.

```lean
theorem proximal_regular_ae {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (P : Space d → Space d) (hP : LipschitzWith 1 P)
    (hprox : ∀ y, y-P y ∈ supportSlopes φ (P y) ∧
      ∀ x, y-x ∈ supportSlopes φ x → x = P y) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∃ ξ : Space d,
      supportSlopes φ x = {ξ} ∧ DifferentiableAt ℝ P (x+ξ) ∧
      LinearMap.det (fderiv ℝ P (x+ξ)).toLinearMap ≠ 0
```

### density_hessian_lower

Nonvacuity / order: g indicator unit ball, φ radial quadratic inside unit ball and linear outside (gradient maps ball onto itself); no free constants.

```lean
theorem density_hessian_lower {d : ℕ} (hd : 1 ≤ d) (g : Space d → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgint : Integrable g volume)
    (hgb : ∃ B : ℝ, ∀ x, g x ≤ B) (hm : 0 < ∫ x, g x)
    (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (hmass : ∀ x r, 0 < r →
      volume (Metric.closedBall (0 : Space d) 1) *
        ENNReal.ofReal ((∫ y in Metric.ball x r, g y)/(∫ y, g y)) ≤
        volume (slopeImage φ (Metric.closedBall x r))) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
      SelfAdjointNonneg L ∧
      (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
        ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
      (volume (Metric.closedBall (0 : Space d) 1)).toReal * g x / (∫ y, g y) ≤
        LinearMap.det L.toLinearMap
```

### trace_det_amgm

Nonvacuity / order: A=M=identity; exact factor d.

```lean
theorem trace_det_amgm {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin d) (Fin d) ℝ) (hM : PSD M) (hA : PSD A) :
    (d : ℝ) * (M.det * A.det) ^ (1/(d:ℝ)) ≤ pairTrace M A
```

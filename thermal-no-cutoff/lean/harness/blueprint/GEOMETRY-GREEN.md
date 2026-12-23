# E2a: S1, K1–K3 (E01, E07)

Proof obligations are open except the elementary wrapping witness. No additional assumptions on G or positivity of its Fourier transform. The chief has ordered reuse of Part C W2's periodic Green construction after its review, with provenance (commit and original path). The interfaces below specify exactly the required facts. Do not import Part C as a package dependency or construct another incompatible normalization. All proof blocks below should be split into ≤150-line lemmas.

## Canonical geometry (geometry_facts; ~350 lines)

Coordinates on Pos identify EuclideanSpace with three real coordinates using PiLp.toLp_apply. From floor ≤ x < floor+1 obtain wrapVec_mem_cell (already checked); x-wrapVec x is the integer floor vector. A representative in [0,1) has floor zero. Addition of an integer translates the floor by that integer. Thus each coset has unique representative, wrapping is measurable by coordinate floors, projection/lifting satisfy project(lift z)=z. Cell is intersection of six Borel half-spaces. EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp identifies Haar with product real volume, so measure cell=1. Subtype.val measurable embedding for Borel subset; comap_apply identifies position volume exactly, not a probability on the entire lift. Trap positionDomain=univ and the same identification gives usual Lebesgue measure. For d=x−y, r_i=d_i−floor(d_i+1/2) in [-1/2,1/2), so |r_i|≤|d_i+k_i| for every integer k_i, equality for k_i=−floor(d_i+1/2). Summing squares and taking square roots proves min formula; d=0 modulo lattice iff min zero. Symmetry by k→−k. The triangle inequality follows by adding the two integer minimizing vectors and applying Euclidean triangle. Then |distance(x,y)−distance(x',y')|≤‖x−x'‖+‖y−y'‖, which proves lift continuity across seam and invariance under arbitrary shifts of lifts by lattice elements. This gives actual law and metric geometry, not an unwrapped law approximating probability.

## K1 construction / uniqueness (~1500–2300 lines, reuse W2)

Use W2's construction from Part C. Need precise periodic distributional equation, not just off-lattice Δ G = 4π. Match the sign and zero mean with TorusGreenSpec; value zero at lattice is convention on a null set. Source-proof route:
- Choose even C∞ cut-off χ equal 1 on B(0,1/8) and supported in B(0,1/4). Periodize χ/r with each fundamental-cell value measured as locally integrable, assigning any finite value on lattice. Test against smooth periodic φ; in punctured region integration by parts twice, boundary integral as ε→0 gives 4π φ(0) (outward normal of punctured domain points toward origin; ∂_n(1/r)=+1/ε²), other term O(ε‖∇φ‖∞). Smooth residual k=-Δ(χ/r) outside zero extends by zero near origin. Its integral over cell =−4π by φ=1. Desired correction solves -Δw = −4π−k, smooth periodic zero-average RHS f.
- For m∈Z³\{0}, Fourier coefficient fhat(m); integrate by parts along a maximal coordinate |m_i|≥|m|/sqrt3 repeatedly with cancelling periodic boundary. For every j, |fhat(m)|≤C_j(1+|m|)^(-j). Define w_m=fhat(m)/(4π²|m|²), w_0=0. ∑ termwise derivative of order l absolutely uniformly converges by j>l+4, using lattice shell cardinal O((1+R)^3) and dyadic summation. Termwise differentiability: uniform convergence of each derivative on compact sets, fundamental theorem along coordinate lines. The smooth residual equals its Fourier series by density of trigonometric polynomials or Fejér approximate identity: product one-dimensional Fejér kernels normalized, tail outside each δ tends to zero using sin denominator estimate, so convolutions converge uniformly. Conjugation symmetry gives real w. Subtract average of χ/r; mean-zero solution G. Since w smooth and χ=1 near zero, G=1/r+smooth local correction (extend local term globally with cutoff).
- Uniqueness: if G1,G2 satisfy spec, difference extends smoothly at each lattice point because singular parts cancel. Assign extended smooth value at the lattice for this difference (the original defaults agree at lattice). Periodic smooth H satisfies distributional ∫H(-Δφ)=0. Choose φ=H, integrate by parts each coordinate on cell, periodic boundary cancels; ∫∑|∂_i H|²=0; continuity ⇒ gradient identically zero, H constant, mean zero ⇒ zero. Equality outside lattice and default equality at lattice. Reflection G(-x) satisfies spec by change of variables over the periodic cell, hence even. Distribution equation tested against compact support off lattice implies ΔG=4π there: smooth residual has zero integral against every localized bump; if nonzero at one point choose nonnegative bump supported in sign neighbourhood. Periodize this test using disjoint shifts. This also supplies the off-lattice equation to K2.
- Bound: on distance <R/2 use formula 1/r and smooth correction; r≥R/2 compact quotient away from lattice gives bounded derivatives, choose single C. Euclidean formulas ∇1/r=−x/r³, Hess=3x⊗x/r⁵−I/r³. Lower bound −C from positive singular and exterior compact. For density measure use near/far split at fixed radius (torus ≤1/4); near integral r^{-s} over 3d ball =4π R^{3-s}/(3−s), s=1,2; bounded density multiplies constant. Far integrand bounded and total mass one. Squared kernel uses s=2. These bounds are uniform in the frozen mark, since shift on torus preserves cell measure (tile translates) and mass/bound. A's integrableOn_rpow_norm_ball and integral_rpow_norm_ball supply the radial integrals.

## K2 Newton split (~900–1200 lines)
For bump defined in Green.lean, smoothness at radius 1 from e^{-1/u} and all derivatives tending zero as u↓0 (polynomial u^{-k} times e^{-1/u}→0). Nonnegative, positive on B(0,1/2), finite compact integral. Change variables x=a y using Haar scaling gives η_a normalization. ν_a=η_a*η_a even radial by orthogonal covariance, nonnegative, smooth by differentiation under compact support, mass one by Tonelli/Fubini. Support ≤2a by triangle inequality.
Newton average for |x|=r>0, shell radius s>0: orient x along e₁ by orthogonal map, uniform sphere measure yields cosine u with density 1/2 on [-1,1]. Integral (1/2)∫_{-1}^1 (r²+s²−2rsu)^(-1/2) du = ((r+s)−|r−s|)/(2rs)=1/max(r,s). If r=s, evaluate as improper at u=1 using primitive and square-root limit; s=0 trivial constant. Establish polar coordinate substitution (or existing A polar volume proof) and integrability by r^-1. Radial ν convex combination of shells, hence ≤1/r and equals 1/r for r≥2a. At x=0 euclidH definition 0, never used as physical force. Periodic H uses finite support in translate cells: for 2a<1/8 at most one k has nonzero H(x+k); hence bound by 1/distance and same cutoff. Off lattice equality G=g+periodized H+c: apply distributional -Δ to convolution G*ν and H, they sum to -ΔG; difference smooth near lattice after cancellation of 1/r, harmonic periodic ⇒ constant by same uniqueness energy proof. No exact split claimed at lattice. g smooth by derivatives on ν (compact support, G locally integrable); uniform |g|≤C/a from ‖ν‖∞≤Ca^-3, integrating r^-1 at r≤a produces Ca^-1; rest potential bounded by C/a, mass ν=1. On torus one may integrate over translated cell pieces, at most bounded many near lattice. Row H bound: integrate Cρ r^-1 on B(0,2a) ⇒ C Cρ a²; squared ⇒ C Cρ a. All statements independent of N and density choice.

## K3 positive quadratic form, complete paper proof (~800–1200 lines)
Fix N and X, signed finite measure m=Σδ_{X_i}−N μ, mass 0 and total variation ≤2N. Smooth by η_a to signed density M=η_a*m. ‖M‖∞≤2N‖η_a‖∞, ‖M‖₁≤2N; all integrals below absolutely convergent: split |G(x−y)| at distance 1/4 and use these L∞,L1 estimates as in K1. Fubini and η even give ∫∫ G(x−y)M(x)M(y)dxdy=∫∫ g(x−y)dm(x)dm(y), exactly ∑_{ij} g°(X_i,X_j). On torus the smooth periodic potential U=G*M satisfies −ΔU=4πM (mean M zero), so energy = (4π)^−1 ∫|∇U|²≥0 by integrating each coordinate by parts. No Fourier positivity theorem is assumed.
For Euclidean trap use exact Gaussian integral: for r>0 substitute u=r√t to obtain 1/r=π^-1/2 ∫_0^∞ t^-1/2 e^{-t r²}dt. Diagonal null for M dx; interchange through absolute energy finite proved above by Tonelli applied |M(x)M(y)|. For each t>0, completing the square gives
e^{-t|x−y|²}=(4t/π)^{3/2}∫ e^{-2t|x−z|²}e^{-2t|y−z|²} dz.
Fubini justified by absolute mass times bounded Gaussian kernel. Energy at t equals (4t/π)^{3/2}∫(∫e^{-2t|x−z|²}M(x)dx)^2 dz≥0. Integrate weight t^-1/2 to prove desired nonnegativity. Gaussian integral is product of three real one-dimensional integrals via EuclideanSpace equivalence. This is positive form with no sign assumption on M.
The smooth B lower bound: g° symmetric, ∑_{i<j}g°=(∑_{ij}g°−∑_i g°(X_i,X_i))/2. Since |g|≤C/a and μ probability, |g°|≤4C/a; q=1/N ⇒ B_g≥−2C/a. N=1 zero pair sum and bound trivially; N=0 used only in the quadratic form (empty). The moment bounds for H feed P5 separately. All constants before a,N,array,ρ given geometry and density bound.

## Exact Lean interfaces (E2a checkpoint)

API signatures: see lean/Names.lean and NAMES-E2a.txt; source-specific W2/Part C copying awaits checked provenance.

### wrapVec_mem_cell

Size: checked 5 lines lines. Nonvacuity / order: Any x, e.g. 0; floor inequalities exact.

```lean
theorem wrapVec_mem_cell (x : Pos) : wrapVec x ∈ cell
```

### geometry_facts

Size: 350 lines. Nonvacuity / order: Torus 0 and trap ω=1; geometric identities no adjustable constants.

```lean
theorem geometry_facts :
    MeasurableSet cell ∧ (volume : Measure Pos) cell = 1 ∧
    (∀ x, wrapVec x ∈ cell ∧ x-wrapVec x ∈ lattice) ∧
    (∀ x ∈ cell, wrapVec x=x) ∧
    (∀ x k : Pos, k ∈ lattice → wrapVec (x+k)=wrapVec x) ∧
    (∀ g, Measurable (wrap g) ∧ Measurable (project g) ∧
      ∀ z : Phase g, project g (lift g z)=z) ∧
    (∀ x y, distance .torus x y =
      sInf {r | ∃ k ∈ lattice, r=‖x-y+k‖}) ∧
    (∀ g x y, 0 ≤ distance g x y ∧ distance g x y ≤ ‖x-y‖ ∧
      (distance g x y = 0 ↔ x-y ∈ singularSet g)) ∧
    (∀ g, Continuous (fun p : Pos × Pos => distance g p.1 p.2)) ∧
    (∀ g x y z, distance g x z ≤ distance g x y + distance g y z) ∧
    (∀ g x y, distance g x y = distance g y x) ∧
    (∀ g x y, distance g (wrap g x).val (wrap g y).val = distance g x y) ∧
    (∀ g, MeasurableEmbedding (Subtype.val : Position g → Pos))
```

### torusGreen_exists_unique

Size: W2 reuse, 2300 lines. Nonvacuity / order: Constructive cutoff and Fourier correction above; no assumed G.

```lean
theorem torusGreen_exists_unique : ∃! G, TorusGreenSpec G
```

### torusGreen_facts

Size: 50 lines. Nonvacuity / order: Constructed G; choose unique witness then reflect, no constants.

```lean
theorem torusGreen_facts :
    TorusGreenSpec torusGreen ∧ (∀ x, torusGreen (-x) = torusGreen x)
```

### torusGreen_poisson_off

Size: 100 lines. Nonvacuity / order: x=(1/4,0,0) off lattice; exact.

```lean
theorem torusGreen_poisson_off (x : Pos) (hx : x ∉ lattice) :
    laplacian torusGreen x = 4*Real.pi
```

### green_bounds

Size: 250 lines. Nonvacuity / order: Torus ρ=1 or trap Gaussian; C geometry, then B after M, before ρ,x.

```lean
theorem green_bounds (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧
      Measurable (green g) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (green g) (singularSet g)ᶜ ∧
      (∀ x, green g (-x) = green g x) ∧
      (∀ x ∉ singularSet g,
        -C ≤ green g x ∧ |green g x| ≤ C*(1+(distance g x 0)⁻¹) ∧
        ‖gradient (green g) x‖ ≤ C*(1+(distance g x 0)^(-2 : ℝ)) ∧
        ‖fderiv ℝ (gradient (green g)) x‖ ≤ C*(1+(distance g x 0)^(-3 : ℝ))) ∧
      (∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧ ∀ ρ, probabilityDensity g M ρ →
        ∀ x : Position g, Integrable (fun y => green g (x.val-y.val)) (mu g ρ) ∧
          Integrable (fun y => (green g (x.val-y.val))^2) (mu g ρ) ∧
          (∫ y, |green g (x.val-y.val)| ∂mu g ρ) ≤ B ∧
          (∫ y, (green g (x.val-y.val))^2 ∂mu g ρ) ≤ B)
```

### mollifier_facts

Size: 450 lines. Nonvacuity / order: a=1/32; exact scaling and Newton average, no constants.

```lean
theorem mollifier_facts (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (eta a) ∧ ContDiff ℝ (⊤ : ℕ∞) (nu a) ∧
    (∀ x, 0 ≤ eta a x ∧ 0 ≤ nu a x) ∧
    (∀ x y, ‖x‖=‖y‖ → eta a x=eta a y ∧ nu a x=nu a y) ∧
    (∀ x, a ≤ ‖x‖ → eta a x=0) ∧
    (∀ x, 2*a ≤ ‖x‖ → nu a x=0) ∧
    Integrable (eta a) volume ∧ Integrable (nu a) volume ∧
    (∫ x, eta a x)=1 ∧ (∫ x, nu a x)=1 ∧
    (∀ x, 0 ≤ euclidH a x ∧ euclidH a x ≤ invRadius x ∧
      (2*a ≤ ‖x‖ → euclidH a x=0))
```

### green_split

Size: 600 lines. Nonvacuity / order: Torus uniform density, a=1/32; C after g,Cρ before a,ρ,x.

```lean
theorem green_split (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) ∧
      (∀ x, |smoothGreen g a x| ≤ C/a) ∧
      Measurable (shortGreen g a) ∧
      (∀ x, 0 ≤ shortGreen g a x ∧
        shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2*a ≤ distance g x 0 → shortGreen g a x=0)) ∧
      (∃ c : ℝ, ∀ x ∉ singularSet g,
        green g x = smoothGreen g a x + shortGreen g a x + c) ∧
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ x : Position g,
        Integrable (fun y => shortGreen g a (x.val-y.val)) (mu g ρ) ∧
        Integrable (fun y => (shortGreen g a (x.val-y.val))^2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val-y.val) ∂mu g ρ) ≤ C*a^2 ∧
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a
```

### smooth_positive_form

Size: 1000 lines. Nonvacuity / order: Uniform density, any array including empty; positivity no constant.

```lean
theorem smooth_positive_form (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (X : Fin N → Position g) :
    0 ≤ ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val))
      (X i) (X j)
```

### smooth_B_lower

Size: 100 lines. Nonvacuity / order: Any array, N≥1; C geometry and density bound before a,ρ,N,X.

```lean
theorem smooth_B_lower (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 1 ≤ N →
        ∀ X : Fin N → Position g,
          -C/a ≤ Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val)) N X
```

# F6–F8 — fast core passages (Gate D2b)
All uses of D3a, D10–D12 and X5 are to the declared proof nodes, not extra assumptions on particle dynamics. Fixed D, Δ, σ∈(0,1/2], B; c absolute small from F8a, N₀ and C/log exponent before trajectories, prefix, scale, level, finite frame tests. At each fixed level there are finitely many deep excursions, including when level critical (V2). All direction vectors are used only when nonzero-speed proven.

## F6 convex softmax metric (~1200–1800 lines)
For each frame b with ‖b‖≤N^(D+2), translate all Z by initial mean (frameCenter, no absolute position bound). For τ≤HT, velocities≤N^D and distances at t=0≤N^D; H≤8N^D and T≤N^D, so ||Z_i−frameCenter||≤C(N^{2D}+N^{3D+2}+N^{2D})≤N^{4D+6} eventually, also chords because ball convex. Far frames: number of excursions per pair ≤4N^{2D} by travel bound in physical t; χ endpoint≤exp(-‖b‖+N^D), tail ∑_{‖b‖>N^{D+2}} ≤C exp(-N^{D+2}/2) times polynomial. Thus level cost ≤C ell k² (also for restricted selection, since nonnegative). Define κ=N^{-10(D+1)}, R=N^{4D+6}, compact ball B=closedBall(center,R). For arbitrary convex Lip1 φ (not necessarily differentiable), a(ξ)=max_{z∈B}(ξ·z−φ(z)) finite attained by continuity; Lipschitz in ξ with constant sup_B ‖z‖ finite (even huge origin harmless), hence measurable/continuous. Dξ(z)=φ(z)+a(ξ)−ξ·z≥0 for z∈B, ≤4R when ξ∈B1 by taking maximum over z'∈B and bounding |φ(z)−φ(z')|+|ξ·(z'−z)|≤4R. If ξ is supporting slope at z∈B (X1 supportSlopes_compact), then a(ξ)=ξ·z−φ(z), gap 0. Set dξ=sqrt(κ+Dξ).
For u>0 softmaxTest=u log ∫_{B1}exp((ξ·z−a(ξ))/u)dξ; continuous positive integrand over compact ball of positive finite volume, normalizer strictly positive finite for every z. Differentiation in z all orders valid on bounded neighborhood by compact slope and bounded exponent. Gradient = weighted mean slope (by quotient derivative), Hessian quadratic form = u^-1 variance of ξ·h (differentiate once more); PSD, norm≤4/u, Lip1 (gradient norm≤1), smooth C∞ with explicit (⊤ : ℕ∞). Normalize probability P_u(dξ)=e^-Dξ(z)/u /∫ e^-D/u, same weights. For convex compact C_s={ξ∈B1:Dξ(z)≤s}, contains a supporting slope ζ (Dζ=0). For u>0 C_u has positive volume: continuity at ζ gives intersection of small ball with B1, positive even ζ on boundary (internal small ball along radius). For t≥1 contract C_{tu} about ζ by 1/t; convexity in ξ (a is supremum of affine) maps into C_u, and volume scales t^{-d}. Thus |C_{tu}|≤t^d|C_u|. Partition layers ju≤D<(j+1)u ⇒ normalizer≤∑e^-j(j+1)^d |C_u|=C_d|C_u|; on C_u density≥e^-1/(C_d|C_u|). For any direction h, take extreme points of C_u attaining max/min of ξ·h. Contract C_u toward each extreme by factor 1/4; both contracted sets in C_u, volume 4^-d|C_u|, P_u mass≥c_d each, projections separated by at least half width. Variance = half E[(ξ−ξ')·h]^2 for independent pair ⇒ ≥c_d width².
Along AC curve Z on B given by integrable derivative, Z differentiable a.e. (FTC for Bochner finite dimensions) and φ∘Z AC (Lipschitz composition), differentiable a.e. For the integral representation prove AbsolutelyContinuousOnInterval via the disjoint-interval criterion absolutelyContinuousOnInterval_iff and absolute continuity of the integral of ‖Z'‖. Use LipschitzWith.comp_absolutelyContinuousOnInterval, LipschitzOnWith.comp_absolutelyContinuousOnInterval and AbsolutelyContinuousOnInterval.ae_differentiableAt for the scalar composition. For the increment use AbsolutelyContinuousOnInterval.integral_deriv_eq_sub on the subinterval; a.e. derivative is integrable by intervalIntegrable_deriv. These names are checked in Names-D2b.lean. At such t, for every support slope ζ of φ at Zt, one-sided supporting inequalities yield (φ∘Z)'=ζ·Z' (both sides). This common a.e. event independent of ξ. Since κ>0, sqrt chain at t gives derivative dξ'=((ζ−ξ)·Z')/(2dξ). Take first dyadic u=2^jκ≥dξ² (exists up to scale count since κ+D≤5R), u≤2dξ² and both ξ,ζ∈C_u. Then |dξ'|²≤(width²)/(4dξ²)≤C_d variance/u≤C_d Qφ(Z)[Z',Z']. Sum all positive Hessian forms (metricEnergy). AC of gapMetric on B (sqrt argument≥κ, D Lip≤2 on B), so squared endpoint increment ≤duration∫|dξ'|² by CS. Use lintegral energy on arbitrary AC curves: it may be infinite without L² derivative; along actual C¹ paths or affine chords energy finite and convert. This is why convex_gap_metric uses extended integral in its last conclusion. No differentiability of global convex φ assumed, and no optimizing slope measurability needed.

## F7 marked metric budget (~500 lines)
For frame b and each softmax scale smooth admissible φ_{b,j}, count O(log(R/κ))=O_D(L). Sum family action across b at each j ≤ J by definition. For velocity differences ≤3, weight χ_i≤e³χ_u along chord, ψ(W)=1. Difference of frame Z_i−Z_j=(0,r Pn)=r frameP, same τ. For i≠j c_ij=F_H/r, so c_ij·r²=S_H; counting directed ordered pairs costs factor2. For i=j, c_ii=ell but chord vector 0 hence metricChord=0. Thus ∫Σ χ_i[K_i^φ+Σ c_ij P_ij^φ]≤C Σ_j A_{softmax}≤CLJ. This inequality uses convex Lip1 test family, not their own Hessians, crucial for nonsmooth atomic convex allocation in G11.
Frame trimming is handled before using metric ball; if force sum angular direction has no b, no trimming needed. For actual smooth φ, slack estimate D7 uses supporting slope at any z∈B.

## F8a duration ranks and exterior discard (~650 lines)
At fixed τ and anchor i, active duration s_ij is duration of unique retained fast excursion of pair containing τ strictly interior (disjoint intervals). For s_ij≥s>0, at least one side extends ≥s/2. At least half of m such neighbors have same side; on that half-segment all these distinct neighbors satisfy r≤1, so M_i≥m/(2·8)=m/16. Choose any of those edges, fast condition ell d∫_e(M_i+M_j)≤c and d≥s, integral over segment≥ms/32 ⇒ ell m s²≤32c. Sorted mth duration ≤C/√(ell m). Sum ranks 1..n≤k using Σm^-1/2≤2√k and Σm^-1≤1+log k≤C_D L from k≤N^D. Gives ellΣ s≤C√(ell k) and ellΣ s²≤C_D L, valid at endpoints because open interiors. Using strict exterior bad condition d∫_e(|f_i|+|f_j|)/H²>c, cost per bad edge ≤C ell (summed frames bounded). Thus cost ≤C ell ∑ d∫_e (|f_i|+|f_j|)/H² = C ell∫Σ_i |f_i| H^-2 Σ_j s_ij by finite sum and disjoint intervals, ≤C√(ell k) E/H. For the rest both fast and exterior-good. Relative internal acceleration on r_ij≤1 bounded C ell(M_i+M_j): mutual force ≤C ell and near sources at distance≤4 from either endpoint each cost≤C ell accounted by weight≥1/125; far sources use derivative Coulomb bound |D F|≤C r^-3 along segment. Integrate osc W over e: d osc W≤C c. Choose a single c≤1 small with Cc≤1/8 (all near caps uniform σ≤1/2), yields osc≤1/(8d). Depth from ρ≥1/2 to belowρ/2 forces d sup|W|≥1/4. Hence min≥1/(8d), max≤2 min, and max≤2 since endpoint speed≤1. Mean W = (x^+−x^-)/d, norm≤2/d, so max≤(2+1/8)/d. In particular d≥1/8, only fixed factors.

## F8b-c rotation and triple pressure (~1600 lines)
For good fast excursion define ω=W/|W|, B_e=sup_e |x×ω| (continuous since min speed>0). derivative x×ω = x×ω' a.e., x≤1, so B≤(1/d)∫|x×ω|+∫|ω'|≤C∫|x×W|+∫|ω'|. For endpoints compare rank-one projectors of n^-,ω^- and ω^+,n^+ (rankOne_sine X5); difference ≤2B/ρ+∫|ω'|, hence B+d_e≤C∫(|x×W|+|ω'|). On deep passage r≤1, ell|x×W|≤ell r^(1−σ)|W_perp|=F_H|W_perp|, integrated dτ converts to F|w_perp|/H², for |w|≤1 pay T, otherwise W (since min(1,|w|)=1). Disjoint same pair arcs ⇒ summed ≤(T+W)/H². Direction derivative norm ≤|ω×W'|/|W|≤C d times transverse acceleration. Exterior summed after multiplying ell paid √(ell k) E/H as above.
Internal source l at i with r_il<N^-1: F_H≤ell N^-1/2, use rank sum ellΣ_j d≤C√(ell k), times n² possible i,l and HT ⇒ cost C ell^{3/2} k^{5/2} HT N^-1/2≤C ell k² (H√ell k=√λk≤1; T≤N^{5/12}). Source with |W_il|>1: rank sum gives C√(ell k)∫Σ F_H on these, ≤C√(ell k)W/H² because |w|>H≥1. For remaining let q_ij=ell s_ij² and y_il=√(r_il F_H) n_il (0 for i=l); |ω×n_il|=|W_ij×y_il|/(|W_ij|√(r_il F_H)). Multiplying ell d F_H yields C q_ij√(F_H/r_il)|W_ij×y_il|. For N^-1≤r_il<1, factor ≤√ell N^{σ/2}; shell R≤r_il<2R, R≥1, ≤√ell R^-3/2. i,j relative r≤1 and W≤2, source l |W_il|≤1. Thus common bin nearest anchor integer; physical common cube side16R (R=1 near), average translation as in D10.
Within cube m labels, tensor A=Σ_{i<j} W⊗², S=Σ_{i<l} y⊗². In eigenbasis of A, for coordinates α≠β:
∑_{ijl}q_ij W_{ij,α}²≤m ∑_{ij} 2q_ij[(V_i−mean)_α²+(V_j−mean)_α²]≤4L m∑_i(... )²=4L A_{αα}.
∑_{ijl}q_ij y_{il,β}²≤L∑_{il} y_{il,β}²=2L S_{ββ}, by row/col cap. Norm of cross bounded by sum coordinate products over α≠β (including both orientations); C-S gives ≤√8 L Σ_{α≠β}√(Aαα Sββ)≤√48 L√(tr A tr S−tr AS). Constant 12 in weighted_triple_tensor safe, m=0 empty. Since this is invariant under orthogonal change, use diagonalization real PSD (or X5 proof pattern). D12 plane bound integrated sum over bins/cubes ≤C R J^{3/2}; average offsets, then sum far radii R^-3/2·R=R^-1/2. Near cost C L N^{σ/2}√ell J^{3/2}; budget W/T from D10–12 and E≤Bk gives C L^C(√λ J^{3/2}+λJ²) using J≥k and ell≤λ. This proves fast_impact_budget choosing c at most c from F8a.
## F8d affine endpoints and final price (~650 lines)
Minimum r occurs interior of deep passage, r'=0 ⇒ x·W=0 with W≠0, r at min≤B_e. For trimmed b choose a support slope of φ_b at Z_i(τ₀); supporting gap at both Z_i,Z_j (same time) ≤2r≤2B. F6 path metric, d²=κ+D, endpoint sqrt increment squared ≤C d∫K_l. Hence sup gap along e ≤C(B+κ+d∫K_l), for l=i,j. D7 chord slack at level ρ≥1/2 bounds integral |p·(G−ξ)| by endpoint gaps/ρ; affine replacement error at either end. Direction change with fixed ξ (norm≤1) costs ||n^-⊗n^-−n^+⊗n^+||=d_e applying P projection (contractive).
Compare weights at endpoints to throughout excursion: ∫_e |V_i'|≤c/d+ell∫√(k M_i)≤c/d+√(k ell)√(ell d∫M_i)≤c/d+C√(c k ell)≤C since d≥1/8. Inequality for force row by C-S: F_H≤C ell (1+r)^-2≤C ell (1+r)^-3/2. Weight ratio ≤exp(C) since logχ Lip1, and |W|≤2 gives comparable other endpoint. Summed affine kinetic error ell∫Σ_{i,b} χ_i K_i Σ_j active duration≤C√(ell k) · (CLJ) by F7, ≤CL√λ J^{3/2}. B_e and angle terms weighted summed b≤C then pay impact_budget. κ cost ell κ count; good fast d≥1/8, disjoint arcs per edge ≤8HT, cost ≤C ell κ k² HT≤C λk² (since H≤8N^D,T≤N^D, κ=N^{-10(D+1)}). Far trimmed frames cost C ell k² by F6; exterior-discard cost F8a; combine to fast_passage_bound. Constants fixed from D,Δ,σ,B (c can be min of speed and impact choices, restricted sums monotone in c).

## Witness conventions for the exact interfaces
Z: n=1, k=1, T=1, zero constant path and zero exterior, fixed D=5, Δ=δ=1/100, 0<σ<δ/2 and λ=N^(-1-Δ), N large; zero or affine test.

S: n=2 straight distinct relative path with constant nonzero impact offset and relative speed 1/2 crossing level 3/4 deeply, exterior cancels bounded internal force; λ=N^(-1-Δ), T=5, k=2, ext bound fixed.

L: a symmetric repulsive two-body radial excursion with minimum 1/16, level 3/4, λ=N^(-δ) / (2N^ε₀) for a fixed tiny ε₀>0; energy gives duration comparable λ^-1/2. Extend before/after by >10√(eta/ell) and put remaining N−2 particles sufficiently far apart/from the pair. Smooth ODE continuous dependence away from zero preserves transverse level crossings, positive minimum, slow speeds, clean cells, small exterior and negative budget; take H=1,D=5,N large. Then rho*<1/32 for fixed small c. This is a nontrivial witness; empty family is also legitimate.

At fixed time/level all sums over actual finite families; any proof-size below is total, to subdivide into ≤150-line lemmas. No witness used as a premise in final statements. For full witness the pair scattering comes from the radial ODE r''=2λ r^(1−σ) up to r=1, energy r'^2=4λ(r^(2−σ)−r_min^(2−σ))/(2−σ), and local extension outside; choose T polynomial and extBound positive. API names checked in lean/Names-D2b.lean, output NAMES-D2b.txt.

## Exact Lean statements

### softmax_test_facts

Size ~200 lines. Nonvacuity: φ=0, centre=0,R=u=1. Constants: normalization exact, no constants.

```lean
theorem softmax_test_facts {d : ℕ} (hd : 1 ≤ d) (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) (hu : 0 < u) :
    AdmissibleTest (softmaxTest φ center R u) ∧
    ∀ z : Space d,
      IntegrableOn (fun ξ : Space d =>
        Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u)) (Metric.closedBall 0 1) ∧
      0 < (∫ ξ in Metric.closedBall (0:Space d) 1,
        Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u))
```

### convex_gap_metric

Size ~650 lines. Nonvacuity: φ=0, κ=R=T=1,constant curve Z=0, derivative0. Constants: dimension then C before φ,R,κ,curve,ξ.

```lean
theorem convex_gap_metric (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Space d → ℝ), ConvexLip φ →
      ∀ (center : Space d) (R κ T : ℝ), 0 < κ → κ ≤ R → 0 ≤ T →
      ∀ (Z Z' : ℝ → Space d),
      IntegrableOn Z' (Icc 0 T) → (∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) →
      (∀ t ∈ Icc 0 T, Z t=Z 0+(∫ s in Icc 0 t, Z' s)) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 T : Set ℝ)),
        ∀ ξ ∈ Metric.closedBall (0:Space d) 1,
          DifferentiableAt ℝ (fun u => gapMetric φ center ξ (Z u) R κ) t ∧
          |deriv (fun u => gapMetric φ center ξ (Z u) R κ) t|^2 ≤
            C*metricEnergy φ center R κ (Z t) (Z' t)) ∧
      ∀ ξ ∈ Metric.closedBall (0:Space d) 1, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        ENNReal.ofReal |gapMetric φ center ξ (Z b) R κ-gapMetric φ center ξ (Z a) R κ|^2 ≤
          ENNReal.ofReal (C*(b-a))*(∫⁻ t in Icc a b, ENNReal.ofReal (metricEnergy φ center R κ (Z t) (Z' t)))
```

### marked_metric_bound

Size ~220 lines. Nonvacuity: S plus zero convex test,H=1,b=0. Constants: D then C,N0 before data,tests.

```lean
theorem marked_metric_bound (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D=D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s,
    (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    ∀ c : FrameTests d, (∀ b ∈ c.frames, ConvexLip (c.test b)) →
    (∀ b ∈ c.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      (∀ b ∈ c.frames, ∀ τ ∈ Icc 0 (H*s), ∀ i,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) ∧
      (∫ τ in Icc 0 (H*s), ∑ b ∈ c.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (c.test b) i +
          ∑ j, markedWeight p a H τ i j*metricChord p a P H τ b (c.test b) i j)) ≤
        C*logScale p.N*stressJReal p a s
```

### trim_frame_budget

Size ~100 lines. Nonvacuity: S and frames including distant integer b. Constants: D then C,N0 before p,a,tests.

```lean
theorem trim_frame_budget (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D=D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ c : FrameTests d, c.Valid →
      let c' := trimFrames p c
      levelBudget p a P H s rho c (fun _ _ _ => True) ≤
        levelBudget p a P H s rho c' (fun _ _ _ => True)+ENNReal.ofReal (C*ell p H*(p.k:ℝ)^2)
```

### active_duration_finite

Size ~45 lines. Nonvacuity: S actual retained fast passage. Constants: exact finite, no constants.

```lean
theorem active_duration_finite {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s rho c τ : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) (i j : Fin n) :
    activeFastDurationENN p a H s rho c τ i j < ⊤
```

### fast_ranks

Size ~160 lines. Nonvacuity: S; choose c=1, λ small. Constants: D then C before data,r,m,c.

```lean
theorem fast_ranks (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      p.D=D → StressData p a → ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n,
      (∀ r > 0, ∀ m : ℕ, 1 ≤ m →
        m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
        r ≤ C/Real.sqrt (ell p H*m)) ∧
      ell p H*(∑ j, activeFastDuration p a H s rho c τ i j) ≤ C*Real.sqrt (ell p H*p.k) ∧
      ell p H*(∑ j, (activeFastDuration p a H s rho c τ i j)^2) ≤ C*logScale p.N
```

### fast_exterior_discard

Size ~100 lines. Nonvacuity: S with exterior negligible (empty discard), or strong prescribed exterior. Constants: c fixed then C before data,frames.

```lean
theorem fast_exterior_discard (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests
      (fun i j e => fastPassage p a H c i j e ∧ ¬fastExteriorGood a H c i j e) ≤
      ENNReal.ofReal (C*Real.sqrt (ell p H*p.k)*budgetE a s/H)
```

### fast_speed_geometry

Size ~220 lines. Nonvacuity: S with λ tiny and tiny exterior. Constants: absolute c,C before all data.

```lean
theorem fast_speed_geometry :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → p.sigma ≤ 1/2 → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ (i j : Fin n) (e : ℝ × ℝ),
    i ≠ j → retainedExcursion a H s rho i j e → fastPassage p a H c i j e →
    fastExteriorGood a H c i j e →
    (∀ τ ∈ Icc e.1 e.2, 1/(C*(e.2-e.1)) ≤ ‖scaledW a H τ i j‖ ∧
      ‖scaledW a H τ i j‖ ≤ C/(e.2-e.1) ∧ ‖scaledW a H τ i j‖ ≤ 2) ∧
    (∀ τ τ' : ℝ, τ ∈ Icc e.1 e.2 → τ' ∈ Icc e.1 e.2 →
      ‖scaledW a H τ i j-scaledW a H τ' i j‖ ≤ 1/(8*(e.2-e.1)))
```

### impact_geometry

Size ~180 lines. Nonvacuity: S with speed 1/2, nonzero impact. Constants: C speed lower constant fixed, exact 12C.

```lean
theorem impact_geometry {n : ℕ} (a : StressPaths n) (H : ℝ) (hH : 0 < H)
    (s rho C : ℝ) (hC : 1 ≤ C) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (p : StressParams) (ha : StressData p a) (hs : s ∈ Icc 0 p.T)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j)
    (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1/(C*(e.2-e.1)) ≤ ‖scaledW a H τ i j‖) :
    ∃ τ₀ ∈ Icc e.1 e.2, scaledR a H τ₀ i j ≤ impactParameter a H i j e ∧
    impactParameter a H i j e+excursionDirection a H i j e ≤
      12*C*(∫ τ in Icc e.1 e.2,
        crossNorm (relX a (τ/H) i j) (scaledW a H τ i j) +
          ‖deriv (fun u => fastDirection a H u i j) τ‖)
```

### weighted_triple_tensor

Size ~140 lines. Nonvacuity: m=2,V1≠V2,antisymmetric y, qij=1,L=2. Constants: 12 universal.

```lean
theorem weighted_triple_tensor {m : ℕ} (V : Fin m → Pos) (y : Fin m → Fin m → Pos)
    (qij : Fin m → Fin m → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hy : ∀ i, y i i=0) (hys : ∀ i j, y j i = -y i j)
    (hq : ∀ i j, 0 ≤ qij i j)
    (hr : ∀ i, (∑ j, qij i j) ≤ L)
    (hc : ∀ j, (∑ i, qij i j) ≤ L) :
    let A := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)
    let S := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (y i j)
    (∑ i, ∑ j, ∑ l, qij i j*crossNorm (V i-V j) (y i l)) ≤
      12*L*Real.sqrt (mixedTrace A S)
```

### fast_impact_budget

Size ~400 lines. Nonvacuity: S with λ small and actual deep fast e. Constants: fixed data then c,C,A,N0 before p,a,H,rho.

```lean
theorem fast_impact_budget (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
    rho ∈ Icc (1/2:ℝ) 1 →
      ENNReal.ofReal (ell p H) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
          fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e)
        else 0) ≤ ENNReal.ofReal (C*(logScale p.N)^A*
        ((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
          p.lam*(stressJReal p a s)^2))
```

### fast_passage_bound

Size ~400 lines. Nonvacuity: S with affine/zero test. Constants: fixed data then c,C,A,N0 before p,a,H,P,rho,tests.

```lean
theorem fast_passage_bound (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → ∀ (P : CoordinateProj d) H s rho,
    (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        ((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
          p.lam*(stressJReal p a s)^2))
```

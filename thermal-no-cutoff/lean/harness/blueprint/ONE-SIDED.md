# E2a P1–P5 (E06/E07): restricted exponential and partition

This derives the probabilistic inputs from independent product structure, not HRB/Freedman/BLM hypotheses. Proof estimates are total lines, subdivide into ≤150-line lemmas. Generic probability measure ν; N≥1, n≤N including n=0. Everything in a linear remainder uses real finite integrals; exponential restrictions expressed with lintegral to avoid Bochner default.

## P1 scalar and centred kernel (~350 lines)
ψ(u)=√(1+u²)−1. Rationalized ψ=u²/(√(1+u²)+1), ≥0, ≤u²/2 and ≤|u|. For |u|≤1, ψ≥u²/(1+√2). For |u|≥1, ψ≥|u|/3 (denominator≤3|u|). ψ'=u/√(1+u²), ψ''=(1+u²)^(-3/2)>0, smooth. For (1+|u|)|ψ'|² /ψ with u≠0 use rationalized ratio (1+|u|)(√(1+u²)+1)/(1+u²)≤6: if |u|≤1 numerator≤2(√2+1)≤6, if ≥1 use (1+|u|)≤2|u| and √(1+u²)+1≤3|u|. At zero direct. For |u|≤1 Taylor e^u≤1+u+(e/2)u², dominated by Aψ for A=4e^Λ, Λ≥1. If u≥1 and u≤Λ, e^u≤e^Λ≤Aψ with ψ≥1/3; if u>Λ left zero and RHS positive. If u≤−1, Aψ≥(A/3)|u|≥|u|, RHS≥1≥e^u.
h row means in [0,b], global mean in [0,b]; centered h° symmetric, h°≥−2b, ∫h°(x,y)dν(y)=0 using probability and symmetry. Joint measurability from Fubini, row integrability after adding bounded terms. ∫|h°|≤4b. L² norm estimate (sum of 4 terms)^2≤4 sum squares; row mean squared ≤∫h² ≤v by C-S, global mean squared ≤v, giving ∫∫h°²≤16v. For each z_m freeze prior X: mean zero; measurability and integrability of ψ(z_m) by ≤|z_m|. RestrictedEvent finite intersection of measurable row tests. If λ≤0 and 4|λ|b≤1, z_m ≤ 2|λ|q·2b(m-1)≤1, hence no restriction.

## P1 conditional product (~400 lines)
Let A=4e^Λ, F_m=∫ψ(z_m(y))dν, F=ΣF_m. For fixed prior coords,
∫ 1_{z_m≤Λ} e^{z_m−A F_m} dν ≤ e^{-A F_m}(1+A F_m)≤1 (because ∫z_m=0). z_m depends solely on coords i<m and current y. Product over m of these nonnegative factors equals 1_C exp(Σ z_m(X_m)−AΣF_m)=1_C exp(2λBj−AF), with ∑z_m=2λ Bkernel (both order conventions enumerate i<j once). Iterate backwards in m using Tonelli and finite product equivalence dropping last coordinate. Each conditional factor ≤1, so ∫ product≤1. For n=0 all products 1, F=0 and B=0. No need exponential integrability in advance. Cauchy-Schwarz for nonnegative integrals on restricted event gives (∫1_C e^{λB})²≤(∫1_C e^{2λB−AF})(∫1_C e^{AF})≤∫ e^{AF}, finite after P2. Can use real integrals after finiteness or ENNReal C-S.

## P2 expectation (~220 lines)
Pointwise F≤∑_m∫|z_m| ≤ 2|λ|q ∑_m (m−1)4b ≤8 n |λ| b. Thus measurable and integrable, exp(sF) integrable for real s. ψ≤z²/2. Expand z_m²; diagonal terms ≤(2λq)²(m−1)∫∫(h°)². Cross terms vanish by conditional independence of X_i and X_j for frozen y, and exact row centring using symmetry. Summing yields E F≤2λ²q² n(n−1)/2·16v≤32λ²v. Bounds are uniform over ν,h and n≤N, including empty sample.

## P3 resampling (~450 lines)
Replace coordinate X_i by y', changing only rows m>i. By convexity ψ(u)−ψ(v)≤ψ'(u)(u−v). Thus positive part F−F^(i) bounded by sum over m>i ∫ |ψ'(z_m)| w_{i,m}(y), w=2|λ|q (h(X_i,y)+h(y',y)+2b). Indeed difference of centred kernels h(Xi,y)−h(y',y)−rowMean(Xi)+rowMean(y'), absolute ≤ indicated terms. Integrated weights over m,y ≤2|λ|q n(2b+2b)≤8|λ|b. Weighted C-S ⇒ square ≤8|λ|b ∑_{m>i}∫|ψ'|² w. Average copy and sum i; E_{y'} h(y',y)≤b. For each m, 2|λ|q Σ_{i<m} h(X_i,y) ≤ |z_m(y)|+4|λ|b (reverse centring and all means ≤b). Copy plus constant terms add ≤6|λ|b. Thus proxy ≤8|λ|b Σ_m∫|ψ'|²(|z_m|+10|λ|b). If |λ|b≤1, ≤80|λ|b Σ∫(1+|z_m|)|ψ'|²≤480|λ|b F. All copy integrals finite since F bounded. This supplies explicit absolute C (e.g. 480) without any variance assumption beyond row bound.

## P4 tensorisation and exponential (~750–1000 lines; blocking complete derivation)
For positive Y bounded a≤Y≤A, ent_P Y=∫Y logY−m log m with m=∫Y. All finite, m≥a. Functional convex: ent_P Y=∫persp(Y,m), persp(u,v)=u log(u/v); for positive pairs, combined u/v is convex combination of individual ratios with weights proportional to v, and r log r convex by second derivative 1/r>0. This proves convexity under mixtures, also arbitrary probability integrals by scalar Jensen with tilted probability density v/m (upper/lower finite). Apply two-coordinate chain identity Ent_{μν}Y=E_ν Ent_μ(Y(·,y))+Ent_ν(E_μY): expand all definitions and cancel the conditional mean log term using Fubini. Convexity just proved gives Ent_ν(E_μY)≤E_μ Ent_ν(Y(x,·)). Iterate across finite coordinates using equivalence Fin(n+1) to first coord and rest, pushforward pi by rectangles, yielding ∑ coordinate entropies for Function.update X i y. No additivity inequality imported.
For Y=e^{sF}, F bounded ≥0 and s>0, in each conditional coordinate:
Ent Y ≤ E[Y logY]−(E Y)E[logY] by log Jensen (log EY≥E logY; multiply positive EY). Covariance=1/2 E_{x,x'}[(e^{sF(x)}−e^{sF(x')})·s(F(x)−F(x'))], identity expand Fubini. By exchanging copies, half integral equals integral over F(x)>F(x'); equality case zero. For a>b, e^{sa}−e^{sb}=e^{sa}(1−e^{-s(a-b)})≤s e^{sa}(a−b) via e^{-v}≥1−v. Hence entropy proxy ≤s² E[e^{sF}∑ E' (F−F^(i))_+²]. Exactly replacementProxy.
Set Φ(s)=log E e^{sF}, finite and smooth, differentiate under integral by bounded dominating derivative M e^{(|s|+1)M}; Φ'(s)=E[F e^{sF}]/E e^{sF}. Φ(0)=0, Φ'(0)=EF. Ent/e^{Φ}=s Φ'−Φ≤c s² Φ' when proxy≤cF. Thus derivative of Φ(s)/s = (sΦ'−Φ)/s²≤c Φ'(s). Integrate from ε to A: Φ(A)/A−Φ(ε)/ε≤c (Φ(A)−Φ(ε)); ε↓0 gives Φ(A)/A≤EF+cΦ(A). Since cA≤1/2, Φ(A)≤2A EF. Apply P3 with c=C0|λ|b, A=4e^Λ; choose c_Λ≤min(1/4,1/(2C0 A)) strictly positive, before all data. P2 EF≤32λ²v. Then C-S P1 gives ∫1_C e^{λB}≤exp(A EF)≤exp(32Aλ²v). CΛ=32A. In particular finite restricted integral, no log0 or default Bochner expectation.

## P5 repulsive partition (~450 lines)
Fix geometry and density bound. K1 yields G lower bounded and uniform L¹/L² rows, adding finite shift C makes uncentred h≥0 without changing centred. μ probability (S2/S4), KernelData verified; choose s0>0 small so s≤s0⇒s b≤c_1. Apply P4 λ=−s with full event (negative_restriction); finite exponential lintegral bound exp(C s²). For s=0 exact 1.
For larger s use K2 g,H split away from singular arguments; diagonals null under independent μ (bounded density, singleton volume zero, finite union). Hence B_G=B_g+B_H a.e., constant cancelled by centring; even if frozen row shifts hit diagonal, single-point exception has μ mass zero. K3 B_g≥−C/a pointwise, exp(-s B_G) ≤e^{Cs/a} exp(-s B_H) a.e. K2 h=H has row b≤C a², v≤Ca; apply P4 negative with s C a²≤c_1. Choose a=c'(1+s)^−1/2 with c'≤1/32 and C c'^2≤c_1. Then bound log ≤ C(s/a+s²a). For s≥1, s/a≤√2 s^{3/2}/c', s²a≤c' s^{3/2}. For s∈[s0,1], upper bounded uniformly and divide by s0² to use min(s²,s^1.5); small s≤min(s0,1) use direct. Convert finite lintegral to real integrability (measurable nonnegative function), log finite. Lower Jensen with E BG=0 by centring and finite pair sums: E exp(-sBG)≥exp(-s E BG)=1. Constants before density and N,s. No repulsive Gibbs proof used. P6 prescribed distinct marks is later: retain B_g lower, delete all ≤kN terms H touching prescribed marks, each ≥−2b q; loss ≤2kb; unmarked product n=N−k (including n=0). Distinct marks needed for split identity, not a new headline assumption.

## Exact Lean interfaces (E2a checkpoint)

API signatures: see lean/Names.lean and NAMES-E2a.txt; source-specific W2/Part C copying awaits checked provenance.

### psi_facts

Size: 90 lines. Nonvacuity / order: Λ=1; A=4 exp Λ before u.

```lean
theorem psi_facts (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ConvexOn ℝ univ psi ∧ ContDiff ℝ (⊤ : ℕ∞) psi ∧
    (∀ x, 0 ≤ psi x ∧ psi x ≤ |x| ∧ psi x ≤ x^2/2) ∧
    (∀ x, (1+|x|)*|deriv psi x|^2 ≤ 6*psi x) ∧
    ∀ x, (if x ≤ Λ then Real.exp x else 0) ≤
      1+x+(4*Real.exp Λ)*psi x
```

### centered_facts

Size: 120 lines. Nonvacuity / order: h=0,b=v=0 on any probability; exact uniform bounds.

```lean
theorem centered_facts {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) :
    Measurable (Function.uncurry (centered ν h)) ∧
    (∀ x y, centered ν h x y = centered ν h y x ∧ -2*b ≤ centered ν h x y) ∧
    (∀ x, Integrable (centered ν h x) ν ∧ (∫ y, centered ν h x y ∂ν)=0 ∧
      (∫ y, |centered ν h x y| ∂ν) ≤ 4*b) ∧
    (∫ x, ∫ y, (centered ν h x y)^2 ∂ν ∂ν) ≤ 16*v
```

### restricted_martingale

Size: 250 lines. Nonvacuity / order: h=0, n=0 or n=N; λ,Λ before integration, constant A chosen by Λ.

```lean
theorem restricted_martingale {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam Λ : ℝ) (hΛ : 1 ≤ Λ) :
    MeasurableSet (restrictedEvent ν h N lam Λ n) ∧
    (∫⁻ X in restrictedEvent ν h N lam Λ n,
      ENNReal.ofReal (Real.exp (2*lam*Bkernel ν h N X -
        (4*Real.exp Λ)*remainder ν h N lam X)) ∂(Measure.pi fun _ : Fin n => ν)) ≤ 1
```

### remainder_expectation

Size: 180 lines. Nonvacuity / order: h=0, n=N; bounds absolute before variables.

```lean
theorem remainder_expectation {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    Measurable (remainder ν h N lam (n := n)) ∧
    (∀ X : Fin n → α, 0 ≤ remainder ν h N lam X ∧
      remainder ν h N lam X ≤ 8*(n:ℝ)*|lam| *b) ∧
    Integrable (remainder ν h N lam (n := n)) (Measure.pi fun _ : Fin n => ν) ∧
    (∫ X, remainder ν h N lam X ∂(Measure.pi fun _ : Fin n => ν)) ≤ 32*lam^2*v
```

### remainder_proxy

Size: 350 lines. Nonvacuity / order: h=0; universal C before all α,ν,h,N,n,λ,X.

```lean
theorem remainder_proxy :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (ν : Measure α)
      [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ),
      KernelData ν h b v → ∀ N n : ℕ, 1 ≤ N → n ≤ N → ∀ lam : ℝ, |lam| *b ≤ 1 →
      ∀ X : Fin n → α,
        replacementProxy ν (remainder ν h N lam) X ≤ C*|lam| *b*remainder ν h N lam X
```

### entropy_tensorisation

Size: 300 lines. Nonvacuity / order: Y=1,a=A=1; exact no hidden constants.

```lean
theorem entropy_tensorisation {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (Y : (Fin n → α) → ℝ) (hYm : Measurable Y)
    (a A : ℝ) (ha : 0 < a) (hY : ∀ X, a ≤ Y X ∧ Y X ≤ A) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) Y ≤
      ∑ i, ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y))
        ∂(Measure.pi fun _ : Fin n => ν)
```

### entropy_proxy

Size: 200 lines. Nonvacuity / order: F=0,M=0,s=1; s fixed before integral.

```lean
theorem entropy_proxy {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M : ℝ)
    (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M) (s : ℝ) (hs : 0 < s) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X => Real.exp (s*F X)) ≤
      s^2 * (∫ X, Real.exp (s*F X)*replacementProxy ν F X
        ∂(Measure.pi fun _ : Fin n => ν))
```

### selfBounding_exponential

Size: 220 lines. Nonvacuity / order: F=0,c=0,A=1; c,A fixed before integrals.

```lean
theorem selfBounding_exponential {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M c A : ℝ)
    (hc : 0 ≤ c) (hA : 0 < A) (hsmall : c*A ≤ 1/2)
    (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M)
    (hproxy : ∀ X, replacementProxy ν F X ≤ c*F X) :
    Real.log (∫ X, Real.exp (A*F X) ∂(Measure.pi fun _ : Fin n => ν)) ≤
      2*A*(∫ X, F X ∂(Measure.pi fun _ : Fin n => ν))
```

### one_sided_exponential

Size: 180 lines. Nonvacuity / order: h=0,b=v=0; c,C after Λ before all laws,kernels,N,n,λ.

```lean
theorem one_sided_exponential (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 4*c ≤ 1 ∧
      ∀ (α : Type u) [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      (h : α → α → ℝ) (b v : ℝ), KernelData ν h b v →
      ∀ N n : ℕ, 1 ≤ N → n ≤ N → ∀ lam : ℝ, |lam| *b ≤ c →
      (∫⁻ X in restrictedEvent ν h N lam Λ n,
        ENNReal.ofReal (Real.exp (lam*Bkernel ν h N X)) ∂(Measure.pi fun _ : Fin n => ν)) ≤
          ENNReal.ofReal (Real.exp (C*lam^2*v))
```

### negative_restriction

Size: 45 lines. Nonvacuity / order: h=0,λ=-1,b=0,Λ=1; exact.

```lean
theorem negative_restriction {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam Λ : ℝ)
    (hlam : lam ≤ 0) (hΛ : 1 ≤ Λ) (hsmall : 4*|lam| *b ≤ 1) :
    restrictedEvent ν h N lam Λ n = univ
```

### partition_estimate

Size: 400 lines. Nonvacuity / order: Uniform torus density; C after geometry,Cρ before all ρ,N,s.

```lean
theorem partition_estimate (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s →
        Integrable (fun X : Fin N → Position g => Real.exp (-s*BG g ρ X))
          (Measure.pi fun _ => mu g ρ) ∧
        1 ≤ (∫ X : Fin N → Position g, Real.exp (-s*BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ∧
        Real.log (∫ X : Fin N → Position g, Real.exp (-s*BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤
          C*min (s^2) (s^(3/2 : ℝ))
```

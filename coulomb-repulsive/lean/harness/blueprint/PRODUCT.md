# D2a — probability inputs P1–P5 (L275–356)

Statements: RepulsiveChaos/Infra/Product.lean. Fixed prescribed source sets, simultaneous weighted estimates only where explicitly proved. No conditional probability on a data-dependent choice. Proofs OPEN except direct GLZ reuse.

## P1 disjoint_tuple_test (~400 lines split)
μ probability on any α, finite collection ι with support≤d. Measurable nonnegative kernel T_a depends only on coordinates in support (factor it through restriction using arbitrary fixed baseline value; if α empty and probability measure impossible, derive nonempty). Integrable so m≥0 finite. Product measure on Fin N. Define W(Z)=sum over ordered n-tuples of indices a_j whose supports pairwise disjoint of ∏ T_a_j(Z); empty supports can be repeated since they depend on no mark, deterministic. Each disjoint product has expectation ∏ m_a by independence of coordinate restrictions (prove finite product split or iterative Fubini, Part A disjoint_tuples_bound proof). Thus E W≤(∑ m_a)^n=m^n. If m=0 finite union ensures each T_a=0 a.e. and choose measurable good event. Else G={W≤(2 e m)^n}; μ(Gᶜ)≤(2e)^(-n)≤ e^-n by Markov.
For arbitrary fixed sample weights w_a∈[0,1], J≥0 bounding all incident row weights, let S=Σw_a T_a. If S>2em+2ndJ then after choosing j<n pairwise disjoint supports the remaining sum of weights with supports disjoint from used labels is ≥S−j dJ>2em. Induct ordered choices/finite sums of products: sum of weighted products over n disjoint choices ≥(2em)^n, strictly greater if violation (first factor strictly greater, others ≥, positive m). Therefore W≥weighted sum>(2em)^n contradiction. No measurability of random weights needed because event G defined only unweighted.
Nonvacuity: constant or indicator kernels; d,n positive integers, m finite; constants exp 1 independent N and all weights. Source names checked Part A Short/S3Product/Disjoint.disjoint_tuples_bound, Infra/Probability/Bernstein, product independence. Writer need prove general mixed support factorization, don't apply fixed-arity lemma without adapting.

## P2 omit_rows (~550 lines split)
Let L=log(2N), p=N^θ, U bounded [0,1], N∫U≤BL^k. Dyadic thresholds u=2^-j between N^-2 and1 (plus final threshold), O(L) levels. At fixed u and b prescribed distinct centres i₁…i_b, condition on their marks. Each other mark independently has prob≤bBL^k/(Nu) (truncated by1) of being a neighbour of some centre. Mean≤bBL^k/u. Include b centres separately. Exponential Bernoulli bound E exp(count)≤exp((e−1)mean). With threshold C(bBL^k/u+b log N+(A+2)p), choose C≥4e, union ≤N^b over choices gives tail ≤exp(−(A+2)p−b log N) for each b (stronger than needed). Sum over b≤N and O(L) levels ≤exp(−A p) for N large. This event covers *all* choices of centres simultaneously.
Greedy at each level on list of remaining labels, while any centre (even removed) has ≥L^{k+K0}/u neighbours, discard all those neighbours, use least label tie. Each centre chosen at most once at that threshold, and removed batches disjoint; all their labels lie in neighbour union of the b used centres. Hence b L^{k+K0}/u≤C(bBL^k/u+bL+(A+2)p), so for K0>2,N large (after constants), absorb b terms, yielding removed count≤C_A p (not just b count). If b=0 no deletion. Intersect lists across levels, total ≤C p L; final row sum bound use levels: on u≤U<2u, at most L^{k+K0}/u entries, contribution ≤2L^{k+K0}; entries below last threshold ≤1/N. Rows include every i and exclude diagonal as specified. To avoid measurable choice, construct each step finite recursion up to N of deleting neighbours of least eligible index; measurability each finite predicate from pair eval; define omit membership as finite if chain, Finset-valued measurable with discrete sigma. Or choose lexicographically first of finitely many good subsets by checking row predicate (fallback univ if none); cardinal/row condition guaranteed on G.
Nonvacuity U=0 or U=1/N; C,K,N0 chosen after θ,A,B,k and before N,law,kernel. Part A omission files give greedy/measurable patterns; their N^θ cap not adequate for log cap, use proof above.

## P3 two_time_mass (~400 lines)
Given padded data S2 and reference flow with transport (F3/referenceFlow_exists), t<s small lag u. Conditional on one arbitrary starting mark z, integrate remaining z'= (x',v') with f_t. Position alone ≤C y³, second ≤C r³ since reference law pushed to f_s. For joint event, fix x' in ball(y), map v'↦(φ s t (x',v')).1. Uniform derivative u Id+O(u³) from variational equation J_x''=DE J_x; integrate on segment between any v',v'' to get secant ≥(u/2)‖v'-v''‖ for small u, independent absolute velocities. Determinant lower bound (u/2)^3 or use inverse Lipschitz ball-volume: for preimage of ball radius r, if empty mass0, otherwise pick any v0 in it; all preimage velocities within 4r/u of v0. Thus volume ≤C r³/u³, no need Jacobian theorem for inequality! Integrate bounded f_t over x' ball volume C y³. Min all 3. Time constants chosen from data before z,y,r, no global time field extension. Nonvacuity positive equilibrium-like sample S4, φ from S2; any t,s padded small lag. Negative time by reversing reference endpoints if needed.

## P4 pair_glz (~10 lines)
Direct wrapper of proved CoulombCutoff.glz_undecoupled_moment (finite bounds and row integrability included). Hypothesis ∫H=0 exact for every frozen mark, symmetric and measurable; bounded sup with finite real M. q≥2. Part A HNorm2/opNormL2/rowNorm/supNorm names retained. For Markov tail at q=2ap, normalized U statistic threshold e C expression as needed in D2c. GLZ constant universal, independent μ,N,p,H. Nonvacuity H=0; p≥2,N≥1.

## P5 conditional_signed_test, conditional_nonnegative_test (~300 lines each, union 80)
On any fixed conditional fibre product of coordinates μ_j (not conditioned on chosen list), X_j measurable with indicated integrability. Set η=γ/16 (any positive smaller fraction works). Choose v=+N^(γ/4) X_j/b or negative for signed. On sample where |X_j|≤b N^-γ, |v|≤1. For signed use polynomial Q(v)=1+v+2v² globally nonnegative (discriminant 1−8<0) and exp(v)≤Q(v) for |v|≤1 (series or Taylor bound e/2<2). Its expectation ≤1+2 (N^(γ/4)/b)^2 E X_j² by centring. For positive, v≥0 globally and 1+2v≥exp(v) for v≤1, expectation bound. Products independent; <=exp(C N^(θ−γ/2)) signed, ≤exp(2 N^(θ−3γ/4)) positive. On event ΣX≥b N^(θ−η), product≥exp(N^(θ+γ/4−η)). Markov gives probability ≤exp(CN^(θ−γ/2)−N^(θ+3γ/16))≤exp(−a N^(θ+η)) for all sufficiently large N (two signs add factor2 absorbed by strict gap). Constants a,γ,θ before N; b>0 arbitrary scale cancels. Integrability of signed polynomial from square and mean, positive polynomial from first mean. Conditioned data event can be arbitrary as long as independent fibres and moment bounds verified there; integrate over conditioning only after pointwise test. If omitting labels arbitrary list family of size≤exp(C p L^K), union probability still much smaller than exp(−ap) by θ=p exponent and positive η. Bound count of subsets deleting ≤CpL^K using choose(N,j)≤N^j (log factor) and integer floor.
`bad_colour_fraction`: sum over finite colours use indicator probabilities: ∫number bad ≤|ι|p. Markov at ε|ι|>0 (nonempty) ≤p/ε. Supply confidence raised by p so ε=N^-j absorbs any fixed exponent.
Nonvacuity zero X_j and arbitrary probability coordinate laws, b positive; tuple tests fixed finite colours. Constants chosen before list/data and b; no conditioning on realised good event. All uses of exponent losses apply strictly positive γ.


## Exact Lean interfaces (D2a checkpoint)

### disjoint_tuple_test

Nonvacuity / order: Kernels zero; confidence n and arity d before adaptive weights,J.

```lean
theorem disjoint_tuple_test {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ι : Type v} [Fintype ι] (support : ι → Finset (Fin N))
    (hcard : ∀ a, (support a).card ≤ d)
    (T : ι → (Fin N → α) → ℝ)
    (hTm : ∀ a, Measurable (T a)) (hT0 : ∀ a Z, 0 ≤ T a Z)
    (hint : ∀ a, Integrable (T a) (Measure.pi fun _ : Fin N => μ))
    (hdep : ∀ a Z Z', (∀ i ∈ support a, Z i = Z' i) → T a Z = T a Z') :
    let P := Measure.pi (fun _ : Fin N => μ)
    let m := ∑ a, ∫ Z, T a Z ∂P
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      P Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) ∧
      ∀ Z ∈ G, ∀ w : ι → ℝ, (∀ a, 0 ≤ w a ∧ w a ≤ 1) →
      ∀ J : ℝ, 0 ≤ J →
        (∀ i, (∑ a ∈ Finset.univ.filter (fun a => i ∈ support a), w a * T a Z) ≤ J) →
        (∑ a, w a * T a Z) ≤ 2 * Real.exp 1 * m + 2 * (n : ℝ) * d * J
```

### omit_rows

Nonvacuity / order: U=0; θ,A,B,k before C,K,N₀, then N,μ,U.

```lean
theorem omit_rows {α : Type u} [MeasurableSpace α] (θ A B : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (U : α → α → ℝ),
      Measurable (Function.uncurry U) →
      (∀ z z', 0 ≤ U z z' ∧ U z z' ≤ 1) →
      (∀ z, (N : ℝ) * (∫ z', U z z' ∂μ) ≤ B * logScale N ^ k) →
      ∃ removed : (Fin N → α) → Finset (Fin N),
        (∀ i : Fin N, MeasurableSet {Z | i ∈ removed Z}) ∧
        ∃ G : Set (Fin N → α), MeasurableSet G ∧
        (Measure.pi fun _ : Fin N => μ) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-A * (N : ℝ)^θ)) ∧
        ∀ Z ∈ G,
          ((removed Z).card : ℝ) ≤ C * (N : ℝ)^θ * logScale N ^ K ∧
          ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z), U (Z i) (Z j))
            ≤ C * logScale N ^ K
```

### two_time_mass

Nonvacuity / order: S4 data and its reference flow; B,u₀ before t,s,z,y,r.

```lean
theorem two_time_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ)
    (htransport : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
        CoulombCutoff.initialMeasure (f s)) :
    ∃ B u₀ : ℝ, 0 < B ∧ 0 < u₀ ∧
      ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3))
```

### pair_glz

Nonvacuity / order: H=0; C universal before α,μ,N,p,H.

```lean
theorem pair_glz :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α]
      (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ), 1 ≤ N →
      ∀ (p : ℝ), 2 ≤ p → ∀ H : α → α → ℝ,
      Measurable (Function.uncurry H) → (∀ z z', H z z' = H z' z) →
      (∀ z, Integrable (H z) μ ∧ ∫ z', H z z' ∂μ = 0) →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ z z', |H z z'| ≤ M) →
      eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j))
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt p) * CoulombCutoff.HNorm2 μ H +
          ENNReal.ofReal p * CoulombCutoff.opNormL2 μ H +
          ENNReal.ofReal (p^(3/2 : ℝ)/Real.sqrt N) * CoulombCutoff.rowNorm μ H +
          ENNReal.ofReal (p^2/N) * CoulombCutoff.supNorm H)
```

### conditional_signed_test

Nonvacuity / order: X=0,b=1; η,N₀ after a,γ,θ before N,laws,X,b.

```lean
theorem conditional_signed_test (a γ θ : ℝ) (hγ : 0 < γ) (hθ : 0 < θ) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (α : Type u) [MeasurableSpace α] (μ : Fin N → Measure α)
      [∀ j, IsProbabilityMeasure (μ j)] (X : Fin N → α → ℝ) (b : ℝ), 0 < b →
      (∀ j, Measurable (X j) ∧ Integrable (X j) (μ j) ∧
        Integrable (fun x => (X j x)^2) (μ j) ∧ (∫ x, X j x ∂(μ j)) = 0) →
      (∑ j, ∫ x, (X j x)^2 ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b^2 →
      (Measure.pi μ)
        {Z | (∀ j, |X j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧
          b*(N : ℝ)^(θ-η) ≤ |∑ j, X j (Z j)|} ≤
        ENNReal.ofReal (Real.exp (-a*(N : ℝ)^(θ+η)))
```

### conditional_nonnegative_test

Nonvacuity / order: X=0,b=1; same order as signed.

```lean
theorem conditional_nonnegative_test (a γ θ : ℝ) (hγ : 0 < γ) (hθ : 0 < θ) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (α : Type u) [MeasurableSpace α] (μ : Fin N → Measure α)
      [∀ j, IsProbabilityMeasure (μ j)] (X : Fin N → α → ℝ) (b : ℝ), 0 < b →
      (∀ j, Measurable (X j) ∧ Integrable (X j) (μ j) ∧ ∀ x, 0 ≤ X j x) →
      (∑ j, ∫ x, X j x ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b →
      (Measure.pi μ)
        {Z | (∀ j, X j (Z j) ≤ b*(N : ℝ)^(-γ)) ∧
          b*(N : ℝ)^(θ-η) ≤ ∑ j, X j (Z j)} ≤
        ENNReal.ofReal (Real.exp (-a*(N : ℝ)^(θ+η)))
```

### bad_colour_fraction

Nonvacuity / order: Empty bad sets,p=0; fixed law and colours then p,ε.

```lean
theorem bad_colour_fraction {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι]
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i))
    (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 < ε)
    (hprob : ∀ i, μ (B i) ≤ ENNReal.ofReal p) :
    μ {z | ε * (Fintype.card ι : ℝ) ≤
      ((Finset.univ.filter (fun i : ι => z ∈ B i)).card : ℝ)} ≤
      ENNReal.ofReal (p/ε)
```

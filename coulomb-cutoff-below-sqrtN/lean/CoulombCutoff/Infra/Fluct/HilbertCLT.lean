module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import CoulombCutoff.Infra.Fluct.Sobolev
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The central limit theorem in a separable Hilbert space (infrastructure I7)

Realises the "Hilbert space central limit theorem" used in rev3 §7 (L2307-2308: "At finitely many
times the independent summands defining `Y^♯` satisfy the Hilbert space central limit theorem by
the uniform Fourier bound"); node B.I7.2. The finite-dimensional multivariate CLT is in Mathlib
(`tendstoInDistribution_inv_sqrt_smul_sum_sub`, used for rev4 Remark 7; B.I7.5 is superseded,
DECISIONS 2026-12-17); the Hilbert-space version is not.

Lean form, in Mathlib terms: for a real separable Hilbert space `H` (Borel `σ`-algebra) and
i.i.d. centred square-integrable `X_k : Ω → H`, the laws of `n^{-1/2} ∑_{k<n} X_k` converge
weakly (`TendstoInDistribution`, with limit variable `id` on `(H, γ)`) to a Gaussian measure `γ`
(`ProbabilityTheory.IsGaussian`) on `H` with mean `0` and the covariance of `X_0`
(`covarianceBilin`). The limit is produced, not given.

Also stated: `H^{-r}(ℝ⁶)` (`HNeg r`, B.I7.1) is separable, so the theorem applies to it (as a real
Hilbert space by restriction of scalars; the `MeasurableSpace` instance of `HNeg r` is the Borel
one, `hNegMeasurableSpace` below).

Differs from the paper: the paper cites the theorem without statement; the covariance of the limit
is the covariance of the summand (`covarianceBilin`), which is how the paper identifies it.

Finite products (G50): the application in §7 is to the vector `(𝒴_N(t))_{t ∈ I}` in `I → H^{-r}`,
which carries the sup norm (the product structure used by `restrictTimes` in `convergence_in_law_C`
and by `fluct_clt_fidi`), not an inner product; and `H^{-r}` is a complex Hilbert space. The bridge
`hilbert_clt_pi` states the theorem directly on `ι → H` (`ι` finite, sup norm) for a Hilbert space
`H` over `𝕜 = ℝ` or `ℂ`: `ι → H` is linearly homeomorphic (`PiLp.continuousLinearEquiv`) to
`PiLp 2 (fun _ => H)`, a real Hilbert space for `re ⟪·,·⟫` (`InnerProductSpace.rclikeToReal`), and
convergence in distribution, Gaussianity, the mean and the covariance (`covarianceBilinDual`, on
the dual, which needs no inner product) transfer along a continuous linear equivalence.
`hNeg_separableSpace` is registered as an instance, so that `I → HNeg r` is a Borel space.

Proof of `hilbert_clt` (Ledoux–Talagrand Ch. 10 route): (i) tightness of the laws of
`S_n = n^{-1/2} ∑_{k<n} X_k` by flat concentration (`hilbert_clt_tight`, from
`isTightMeasureSet_of_flat`, `lintegral_enorm_sq_inv_sqrt_sum_le` and
`tendsto_lintegral_enorm_sq_sub_starProjection`); (ii) convergence of the characteristic functions
to `exp(-Var⟪t, X_0⟫/2)` by Mathlib's one-dimensional CLT (`tendsto_charFun_inv_sqrt_sum`);
(iii) a limit point `γ` exists by Prokhorov, is identified by its characteristic function
(`isGaussian_of_charFun_eq_exp_variance`), and the whole sequence converges
(`ProbabilityMeasure.tendsto_of_tight_of_separatesPoints` with the trigonometric polynomials).
`hilbert_clt_pi` follows from `hilbert_clt` through `exists_realInnerProductSpace_equiv_pi` and
`clt_transfer_continuousLinearEquiv`.

Main declarations: `hilbert_clt`, `hNeg_separableSpace`, `hilbert_clt_pi`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction Real
open scoped RealInnerProductSpace ENNReal

/-- The Borel `σ`-algebra of `H^{-r}(ℝ⁶)` (Mathlib has no instance; B.I7.2). -/
noncomputable instance hNegMeasurableSpace (r : ℝ) : MeasurableSpace (HNeg r) := borel _

instance hNegBorelSpace (r : ℝ) : BorelSpace (HNeg r) := ⟨rfl⟩

/-- `H^{-r}(ℝ⁶)` (Fourier side, `L²((1 + |ξ|²)^{-r} dξ)`) is separable (B.I7.2). -/
theorem hNeg_separableSpace (r : ℝ) : TopologicalSpace.SeparableSpace (HNeg r) := by
  have h2 : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have h1 : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hs : SFinite (hNegWeight r) := by unfold hNegWeight; infer_instance
  have : SecondCountableTopology (HNeg r) := by
    unfold HNeg
    infer_instance
  infer_instance

/-- `H^{-r}(ℝ⁶)` is separable, as an instance (B.I7.2, G50; from `hNeg_separableSpace`). -/
instance hNeg_separableSpace_inst (r : ℝ) : TopologicalSpace.SeparableSpace (HNeg r) :=
  hNeg_separableSpace r

section HilbertCLTAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Flat concentration criterion for tightness** (B.I7.2 leaf; risk M). A set `S` of
probability measures on a real Hilbert space `H` is tight if its second moments are bounded and
its mass concentrates uniformly near finite-dimensional subspaces: for every `ε > 0` there is `N`
with `∫ ‖x - P_N x‖² dμ ≤ ε` for all `μ ∈ S`, `P_N` the orthogonal projection on `V N`.
Informal proof (flat concentration; Ledoux–Talagrand, *Probability in Banach spaces*, Ch. 10):
choose
`N_m` with `sup_μ ∫ ‖x - P_{N_m} x‖² ≤ ε 4^{-m}` and `R` with `C / R² ≤ ε`; the set
`K = closedBall 0 R ∩ ⋂_m {x | ‖x - P_{N_m} x‖ ≤ 2^{-m}}` is closed and totally bounded (each
point is `2^{-m}`-close to the compact set `V N_m ∩ closedBall 0 R`), hence compact, and by
Markov `μ Kᶜ ≤ C/R² + ∑_m 4^m ε 4^{-m} 2^{-m} ≤ 2ε`. -/
theorem isTightMeasureSet_of_flat [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {S : Set (Measure H)} (hS : ∀ μ ∈ S, IsProbabilityMeasure μ)
    (V : ℕ → Submodule ℝ H) [∀ N, FiniteDimensional ℝ (V N)]
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hbd : ∀ μ ∈ S, ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≤ C)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ μ ∈ S, ∫⁻ x, ‖x - (V N).starProjection x‖ₑ ^ 2 ∂μ ≤ ε) :
    IsTightMeasureSet S := by
  sorry

/-- **Second moment of a normalised sum** (B.I7.2 leaf; risk M). For `X_k` i.i.d., centred,
square-integrable with values in `H` and any continuous linear `L : H → H`,
`E‖L(n^{-1/2} ∑_{k<n} X_k)‖² ≤ E‖L X_0‖²` (equality for `n ≥ 1`). Informal proof: `Y_k = L X_k`
are independent, centred and square-integrable, so `E⟪Y_k, Y_l⟫ = ⟪E Y_k, E Y_l⟫ = 0` for
`k ≠ l` (independence; e.g. expand in an orthonormal basis, or `IndepFun.integral_mul` on the
coordinates), hence `E‖∑_{k<n} Y_k‖² = ∑_{k<n} E‖Y_k‖² = n E‖Y_0‖²` (identical distribution). -/
theorem lintegral_enorm_sq_inv_sqrt_sum_le [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → H} (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (L : H →L[ℝ] H) (n : ℕ) :
    ∫⁻ ω, ‖L ((Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω)‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ‖L (X 0 ω)‖ₑ ^ 2 ∂P := by
  sorry

open scoped Classical in
/-- **Projections on an exhausting sequence of finite-dimensional subspaces** (B.I7.2 leaf;
risk L). For a dense sequence `d` in `H`, `V N = span {d 0, …, d (N-1)}` and a measure `ν` with
finite second moment, `∫ ‖x - P_{V N} x‖² dν → 0`. Informal proof: `‖x - P_{V N} x‖ = dist(x, V N)`
is nonincreasing in `N` and tends to `0` since `⋃ V N ⊇ range d` is dense; it is bounded by `‖x‖`
(`‖x - P x‖ ≤ ‖x‖`); dominated (monotone) convergence. -/
theorem tendsto_lintegral_enorm_sq_sub_starProjection [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] {d : ℕ → H} (hd : DenseRange d) {ν : Measure H}
    (hν : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν ≠ ∞) :
    Tendsto (fun N : ℕ => ∫⁻ x, ‖x - (Submodule.span ℝ
        (((Finset.range N).image d : Finset H) : Set H)).starProjection x‖ₑ ^ 2 ∂ν) atTop
      (𝓝 0) := by
  sorry

/-- **Identification of the limit** (B.I7.2, step (iii) of the Hilbert CLT). A probability
measure `μ` on a separable real Hilbert space whose characteristic function is
`t ↦ exp(-Var_ν⟪t,·⟫/2)` for a
measure `ν` with finite second moment is Gaussian, centred, with the covariance of `ν`. Informal
proof: for `L = ⟪t,·⟫`, `charFun (μ.map L) s = charFun μ (s t) = exp(-s² Var_ν⟪t,·⟫/2)`, so
`μ.map L = gaussianReal 0 (Var_ν⟪t,·⟫)` (`Measure.ext_of_charFun`, `charFun_gaussianReal`);
hence `IsGaussian μ` (`isGaussian_of_map_eq_gaussianReal`, Riesz), `⟪t, ∫ x dμ⟫ = 0` for all `t`
(`IsGaussian.integrable_id`, `integral_id_gaussianReal`), and `Var_μ⟪t,·⟫ = Var_ν⟪t,·⟫`
(`variance_id_gaussianReal`), so the two symmetric forms `covarianceBilin` agree on the diagonal
(`covarianceBilin_self`, `IsGaussian.memLp_id`) and by polarisation everywhere. -/
theorem isGaussian_of_charFun_eq_exp_variance [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ ν : Measure H} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (h : ∀ t, charFun μ t = Complex.exp (-((Var[fun x => ⟪t, x⟫; ν] / 2 : ℝ) : ℂ))) :
    IsGaussian μ ∧ (∫ x, x ∂μ = 0) ∧ covarianceBilin μ = covarianceBilin ν := by
  set v : H → ℝ := fun t => Var[fun x => ⟪t, x⟫; ν] with hvdef
  have hv0 : ∀ t, 0 ≤ v t := fun t => variance_nonneg _ _
  have hvs : ∀ (s : ℝ) (t : H), v (s • t) = s ^ 2 * v t := by
    intro s t
    simp only [hvdef, real_inner_smul_left]
    exact variance_const_mul s _ _
  have hmap : ∀ t : H, μ.map (fun x => ⟪t, x⟫) = gaussianReal 0 (v t).toNNReal := by
    intro t
    apply Measure.ext_of_charFun
    funext s
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
    have h1 := h (s • t)
    rw [charFun_apply] at h1
    simp only [real_inner_smul_left] at h1
    have h1' : Var[fun x => s * ⟪t, x⟫; ν] = s ^ 2 * v t := variance_const_mul s _ _
    rw [h1'] at h1
    rw [Real.coe_toNNReal _ (hv0 t)]
    convert h1 using 2
    · funext x
      congr 1
      rw [real_inner_smul_right, real_inner_comm]
      push_cast
      ring
    · push_cast
      ring
  have hG : IsGaussian μ := by
    refine isGaussian_of_map_eq_gaussianReal fun L =>
      ⟨0, (v ((InnerProductSpace.toDual ℝ H).symm L)).toNNReal, ?_⟩
    rw [← hmap]
    congr 1
    funext x
    rw [InnerProductSpace.toDual_symm_apply]
  have hint : Integrable id μ := IsGaussian.integrable_id
  have hμ2 : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by simp)
  have hdiag : ∀ x, covarianceBilin μ x x = covarianceBilin ν x x := by
    intro x
    rw [covarianceBilin_self hμ2, covarianceBilin_self hν]
    have h2 := congrArg (fun m : Measure ℝ => Var[id; m]) (hmap x)
    rw [variance_map aemeasurable_id (by fun_prop), variance_id_gaussianReal,
      Real.coe_toNNReal _ (hv0 x)] at h2
    exact h2
  refine ⟨hG, ?_, ?_⟩
  · refine ext_inner_left ℝ fun t => ?_
    have h4 : ⟪t, ∫ x, x ∂μ⟫ = ∫ x, ⟪t, x⟫ ∂μ := (integral_inner hint t).symm
    rw [inner_zero_right, h4]
    have h3 := congrArg (fun m : Measure ℝ => ∫ y, y ∂m) (hmap t)
    rw [integral_map (by fun_prop) (by fun_prop), integral_id_gaussianReal] at h3
    exact h3
  · refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    have hxy := hdiag (x + y)
    have e : ∀ B : H →L[ℝ] H →L[ℝ] ℝ, B (x + y) (x + y) = B x x + B y x + (B x y + B y y) := by
      intro B
      rw [map_add, map_add]
      rfl
    rw [e, e, hdiag x, hdiag y, covarianceBilin_comm (μ := μ) y x,
      covarianceBilin_comm (μ := ν) y x] at hxy
    linarith

/-- Tightness of the laws of `n^{-1/2} ∑_{k<n} X_k` (B.I7.2, step (i) of the Hilbert CLT): flat
concentration (`isTightMeasureSet_of_flat`) with the subspaces spanned by the first `N` points of
a dense sequence, from the second-moment identity and the convergence of the projections. -/
theorem hilbert_clt_tight [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → H} (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    IsTightMeasureSet (Set.range fun n : ℕ =>
      P.map (fun ω => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω)) := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  have hSm : ∀ n : ℕ, Measurable (fun ω => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) :=
    fun n => (Finset.measurable_sum _ fun k _ => hmeas k).const_smul _
  have hfin : ∫⁻ ω, ‖X 0 ω‖ₑ ^ 2 ∂P ≠ ∞ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hL2.eLpNorm_lt_top
    simpa using h.ne
  refine isTightMeasureSet_of_flat (fun μ hμ => ?_)
    (fun N => Submodule.span ℝ (((Finset.range N).image d : Finset H) : Set H)) hfin ?_ ?_
  · obtain ⟨n, rfl⟩ := hμ
    exact inferInstance
  · rintro _ ⟨n, rfl⟩
    rw [lintegral_map (by fun_prop) (hSm n)]
    simpa using lintegral_enorm_sq_inv_sqrt_sum_le hmeas hindep hident hL2 hmean
      (ContinuousLinearMap.id ℝ H) n
  · intro ε hε
    have h := tendsto_lintegral_enorm_sq_sub_starProjection hd (ν := P.map (X 0))
      (by rwa [lintegral_map (by fun_prop) (hmeas 0)])
    obtain ⟨N, hN⟩ := (h.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, ?_⟩
    rintro _ ⟨n, rfl⟩
    set V := Submodule.span ℝ (((Finset.range N).image d : Finset H) : Set H)
    have hc : Continuous fun x : H => ‖x - V.starProjection x‖ₑ ^ 2 := by fun_prop
    rw [lintegral_map hc.measurable (hSm n)]
    have h1 := lintegral_enorm_sq_inv_sqrt_sum_le hmeas hindep hident hL2 hmean
      (ContinuousLinearMap.id ℝ H - V.starProjection) n
    rw [lintegral_map hc.measurable (hmeas 0)] at hN
    exact h1.trans hN.le

/-- Convergence of the characteristic functions (B.I7.2, step (ii) of the Hilbert CLT): for every
`t`, `E exp(i⟪t, n^{-1/2} ∑_{k<n} X_k⟫) → exp(-Var⟪t, X_0⟫/2)`, by the one-dimensional CLT
(`tendstoInDistribution_inv_sqrt_mul_sum_sub`) for `⟪t, X_k⟫`. -/
theorem tendsto_charFun_inv_sqrt_sum [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → H} (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (t : H) :
    Tendsto (fun n : ℕ => charFun
        (P.map (fun ω => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω)) t) atTop
      (𝓝 (Complex.exp (-((Var[fun ω => ⟪t, X 0 ω⟫; P] / 2 : ℝ) : ℂ)))) := by
  have h1 := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k ω => ⟪t, X k ω⟫)
    (Y := id) (P' := gaussianReal 0 Var[fun ω => ⟪t, X 0 ω⟫; P].toNNReal) HasLaw.id
    (hL2.const_inner t) (hindep.comp (fun _ x => ⟪t, x⟫) (fun _ => by fun_prop))
    (fun i => (hident i).comp (by fun_prop))
  have h2 := h1.tendsto_charFun 1
  have hm : P[fun ω => ⟪t, X 0 ω⟫] = 0 := by
    rw [integral_inner (hL2.integrable (by norm_num)) t, hmean, inner_zero_right]
  have hv : 0 ≤ Var[fun ω => ⟪t, X 0 ω⟫; P] := variance_nonneg _ _
  rw [Measure.map_id, charFun_gaussianReal] at h2
  convert h2 using 2 with n
  · have hSm : Measurable (fun ω => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) :=
      (Finset.measurable_sum _ fun k _ => hmeas k).const_smul _
    rw [charFun_map_eq_charFun_map_inner_one hSm.aemeasurable]
    congr 2
    funext ω
    simp [hm, real_inner_comm, inner_smul_left, inner_sum]
  · simp [Real.coe_toNNReal _ hv]

end HilbertCLTAux

/-- **Central limit theorem in a separable Hilbert space** (rev3 L2307-2308; B.I7.2): for `X_k`
independent, identically distributed, centred and square-integrable with values in a separable
real Hilbert space `H`, there is a Gaussian probability measure `γ` on `H` with mean `0` and the covariance of
`X_0` such that `n^{-1/2} ∑_{k<n} X_k` converges in distribution to `γ`. -/
theorem hilbert_clt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → H} (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    ∃ γ : ProbabilityMeasure H, IsGaussian (γ : Measure H) ∧ (∫ x, x ∂(γ : Measure H) = 0) ∧
      covarianceBilin (γ : Measure H) = covarianceBilin (P.map (X 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop
        (id : H → H) (fun _ => P) (γ : Measure H) := by
  set S : ℕ → Ω → H := fun n ω => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω with hSdef
  have hSm : ∀ n, Measurable (S n) :=
    fun n => (Finset.measurable_sum _ fun k _ => hmeas k).const_smul _
  have : ∀ n, IsProbabilityMeasure (P.map (S n)) :=
    fun n => inferInstance
  let μ : ℕ → ProbabilityMeasure H := fun n => ⟨P.map (S n), inferInstance⟩
  have htight0 := hilbert_clt_tight hmeas hindep hident hL2 hmean
  have htight : IsTightMeasureSet
      {((ρ : ProbabilityMeasure H) : Measure H) | ρ ∈ Set.range μ} := by
    convert htight0 using 1
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_range, exists_exists_eq_and]
    rfl
  have hcpt := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨γ, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := μ) (fun n => subset_closure ⟨n, rfl⟩)
  have hν : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 0).aemeasurable).2 hL2
  have hcf : ∀ t, charFun (γ : Measure H) t =
      Complex.exp (-((Var[fun x => ⟪t, x⟫; P.map (X 0)] / 2 : ℝ) : ℂ)) := by
    intro t
    have h1 : Tendsto (fun k => charFun ((μ (φ k) : Measure H)) t) atTop
        (𝓝 (charFun (γ : Measure H) t)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hlim
      simpa [charFun_eq_integral_innerProbChar] using hlim (innerProbChar t)
    have h2 := (tendsto_charFun_inv_sqrt_sum hmeas hindep hident hL2 hmean t).comp
      hφ.tendsto_atTop
    rw [variance_map (by fun_prop) (hmeas 0).aemeasurable]
    exact tendsto_nhds_unique h1 h2
  obtain ⟨hG, hm, hc⟩ := isGaussian_of_charFun_eq_exp_variance hν hcf
  refine ⟨γ, hG, hm, hc, ?_⟩
  refine ⟨fun n => (hSm n).aemeasurable, aemeasurable_id, ?_⟩
  have hγ : ((γ : Measure H).map id).toProbabilityMeasure = γ := by
    ext1
    simp
  rw [hγ]
  change Tendsto (fun n => (P.map (S n)).toProbabilityMeasure) atTop (𝓝 γ)
  have hμ' : (fun n => (P.map (S n)).toProbabilityMeasure) = μ := by
    funext n
    ext1
    simp [μ]
  rw [hμ']
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℂ (μ := μ) ?_
    (A := charPoly continuous_probChar (L := innerₗ H) continuous_inner) ?_ ?_
  · convert htight using 1
    ext ρ
    simp
  · refine separatesPoints_charPoly continuous_probChar probChar_ne_one _ ?_
    exact fun v hv ↦ DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
  · refine fun g hg => ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun (fun t => ?_) hg
    rw [hcf t, variance_map (by fun_prop) (hmeas 0).aemeasurable]
    exact tendsto_charFun_inv_sqrt_sum hmeas hindep hident hL2 hmean t

universe uH uι

/-- **A real Hilbert structure on `ι → H`** (B.I7.2, G50 leaf; risk L). For `H` a separable
Hilbert space over `𝕜 ∈ {ℝ, ℂ}` whose real structure is the restriction of scalars
(`IsScalarTower ℝ 𝕜 H`) and `ι` finite, `ι → H` (sup norm) is linearly homeomorphic over `ℝ` to a
separable real Hilbert space with its Borel `σ`-algebra. Informal proof: take
`F = PiLp 2 (fun _ => H)` with the real inner product `re ⟪·,·⟫_𝕜`
(`InnerProductSpace.rclikeToReal`,
on a type synonym of `H` to avoid the diamond with the given `NormedSpace ℝ H`, the two real
actions agreeing by `IsScalarTower`), `borel F`, and `e = PiLp.continuousLinearEquiv`
(identity on underlying functions; all norms on a finite product are equivalent). -/
theorem exists_realInnerProductSpace_equiv_pi {𝕜 : Type*} [RCLike 𝕜] {H : Type uH}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {ι : Type uι} [Fintype ι] :
    ∃ (F : Type (max uι uH)) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (_ : TopologicalSpace.SeparableSpace F) (_ : MeasurableSpace F)
      (_ : BorelSpace F), Nonempty ((ι → H) ≃L[ℝ] F) := by
  sorry

/-- **Transfer of the CLT along a continuous linear equivalence** (B.I7.2, G50 leaf; risk L).
If `e : E ≃L[ℝ] F` and the normalised sums of `e ∘ X_k` converge in distribution to a centred
Gaussian `γ'` on the Hilbert space `F` with the covariance of `e ∘ X_0`, then the normalised sums
of `X_k` converge in distribution to the centred Gaussian `γ = e⁻¹_# γ'` on `E` with the
covariance (on the dual) of `X_0`. Informal proof: `γ = γ'.map e.symm`; Gaussian
(`isGaussian_map_equiv`); mean `e⁻¹ ∫ x dγ' = 0` (`ContinuousLinearEquiv.integral_comp_comm`);
`covarianceBilinDual γ L L' = covarianceBilinDual γ' (L ∘ e⁻¹) (L' ∘ e⁻¹)`, and on `F`
`covarianceBilinDual` is determined by `covarianceBilin` (Riesz, `F` complete), which pulls back
to `covarianceBilinDual (P.map X_0)`; convergence by the continuous mapping theorem
(`TendstoInDistribution.continuous_comp` with `e.symm`,
`e⁻¹(n^{-1/2} ∑ e X_k) = n^{-1/2} ∑ X_k`). -/
theorem clt_transfer_continuousLinearEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hmeas : ∀ k, Measurable (X k)) (hL2 : MemLp (X 0) 2 P) (e : E ≃L[ℝ] F)
    (γ' : ProbabilityMeasure F) (hG : IsGaussian (γ' : Measure F))
    (hm : ∫ x, x ∂(γ' : Measure F) = 0)
    (hc : covarianceBilin (γ' : Measure F) = covarianceBilin (P.map (fun ω => e (X 0 ω))))
    (ht : TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, e (X k ω)) atTop
      (id : F → F) (fun _ => P) (γ' : Measure F)) :
    ∃ γ : ProbabilityMeasure E, IsGaussian (γ : Measure E) ∧ (∫ x, x ∂(γ : Measure E) = 0) ∧
      covarianceBilinDual (γ : Measure E) = covarianceBilinDual (P.map (X 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop
        (id : E → E) (fun _ => P) (γ : Measure E) := by
  sorry

/-- **Central limit theorem in a finite product of Hilbert spaces with the sup norm** (rev3
L2307-2308; B.I7.2, G50): for `H` a separable Hilbert space over `𝕜 ∈ {ℝ, ℂ}` (`RCLike`), `ι`
finite and `X_k : Ω → (ι → H)` independent, identically distributed, centred and
square-integrable, there is a Gaussian probability measure `γ` on `ι → H` with mean `0` and the
covariance of `X_0` (on the dual) such that `n^{-1/2} ∑_{k<n} X_k` converges in distribution to
`γ`. Bridge to `hilbert_clt` through `PiLp 2 (fun _ => H)` (module docstring). -/
theorem hilbert_clt_pi {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → (ι → H)} (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    ∃ γ : ProbabilityMeasure (ι → H), IsGaussian (γ : Measure (ι → H)) ∧
      (∫ x, x ∂(γ : Measure (ι → H)) = 0) ∧
      covarianceBilinDual (γ : Measure (ι → H)) = covarianceBilinDual (P.map (X 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop
        (id : (ι → H) → (ι → H)) (fun _ => P) (γ : Measure (ι → H)) := by
  obtain ⟨F, _, _, _, _, _, _, ⟨e⟩⟩ :=
    exists_realInnerProductSpace_equiv_pi (𝕜 := 𝕜) (H := H) (ι := ι)
  have he : Measurable e := e.continuous.measurable
  obtain ⟨γ', hG, hm, hc, ht⟩ := hilbert_clt (X := fun k ω => e (X k ω))
    (fun k => he.comp (hmeas k)) (hindep.comp (fun _ x => e x) (fun _ => he))
    (fun k => (hident k).comp he) (e.toContinuousLinearMap.comp_memLp' hL2)
    (by rw [e.integral_comp_comm, hmean, map_zero])
  exact clt_transfer_continuousLinearEquiv hmeas hL2 e γ' hG hm hc ht

end CoulombCutoff

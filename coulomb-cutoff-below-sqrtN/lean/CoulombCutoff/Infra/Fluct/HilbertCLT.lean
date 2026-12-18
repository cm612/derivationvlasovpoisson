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
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hε2top : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεtop two_ne_zero
  set r : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ m with hr
  have hrpos : ∀ m, 0 < r m := fun m => by positivity
  set c : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (r m) ^ 2 with hc
  have hc0 : ∀ m, c m ≠ 0 := fun m => pow_ne_zero _ (ENNReal.ofReal_pos.2 (hrpos m)).ne'
  have hctop : ∀ m, c m ≠ ⊤ := fun m => ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε2
    (fun m => (c m)⁻¹) (fun m => ENNReal.inv_ne_top.2 (hc0 m))
  choose N hN using fun m => htail (δ m) (ENNReal.coe_pos.2 (hδpos m))
  set D : ℝ≥0∞ := C / (ε / 2) with hD
  have hDtop : D ≠ ⊤ := ENNReal.div_ne_top hC hε2
  set ρ : ℝ := D.toReal + 1 with hρ
  have hρ1 : 1 ≤ ρ := by simp only [hρ]; linarith [ENNReal.toReal_nonneg (a := D)]
  have hρpos : 0 < ρ := by linarith
  set cρ : ℝ≥0∞ := ENNReal.ofReal ρ ^ 2 with hcρ
  have hcρ0 : cρ ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hρpos).ne'
  have hcρtop : cρ ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hDle : D ≤ cρ := by
    have h1 : D ≤ ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_toReal hDtop]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h1' : 1 ≤ ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hρ1
    calc D ≤ ENNReal.ofReal ρ := h1
      _ = ENNReal.ofReal ρ ^ 1 := (pow_one _).symm
      _ ≤ ENNReal.ofReal ρ ^ 2 := pow_le_pow_right₀ h1' (by norm_num)
  have hCρ : C / cρ ≤ ε / 2 := by
    rw [ENNReal.div_le_iff hcρ0 hcρtop]
    calc C = ε / 2 * D := (ENNReal.mul_div_cancel hε2 hε2top).symm
      _ ≤ ε / 2 * cρ := by gcongr
  let K : Set H := Metric.closedBall 0 ρ ∩ ⋂ m, {x | ‖x - (V (N m)).starProjection x‖ ≤ r m}
  refine ⟨K, ?_, ?_⟩
  · have hcl : IsClosed K := Metric.isClosed_closedBall.inter
      (isClosed_iInter fun m => isClosed_le (by fun_prop) continuous_const)
    refine TotallyBounded.isCompact_of_isClosed ?_ hcl
    rw [Metric.totallyBounded_iff]
    intro η hη
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1 / 2 : ℝ) < 1)
    let W := V (N m)
    have hB : IsCompact (Subtype.val '' Metric.closedBall (0 : W) ρ) :=
      (isCompact_closedBall _ _).image continuous_subtypeVal
    obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1 hB.totallyBounded (η / 2) (half_pos hη)
    refine ⟨t, htf, fun x hx => ?_⟩
    have hx1 : ‖x‖ ≤ ρ := by simpa using hx.1
    have hx2 : ‖x - W.starProjection x‖ ≤ r m := Set.mem_iInter.1 hx.2 m
    have hPx : W.starProjection x ∈ Subtype.val '' Metric.closedBall (0 : W) ρ := by
      refine ⟨W.orthogonalProjectionOnto x, ?_, (W.starProjection_apply x).symm⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (W.norm_orthogonalProjectionOnto_apply_le x).trans hx1
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (ht hPx)
    refine Set.mem_iUnion₂.2 ⟨y, hyt, ?_⟩
    rw [Metric.mem_ball] at hy ⊢
    calc dist x y ≤ dist x (W.starProjection x) + dist (W.starProjection x) y :=
          dist_triangle _ _ _
      _ < η / 2 + η / 2 := by
          refine add_lt_add_of_le_of_lt ?_ hy
          rw [dist_eq_norm]
          exact hx2.trans hm.le
      _ = η := add_halves η
  · intro μ hμ
    have := hS μ hμ
    have hsub : Kᶜ ⊆ {x | cρ ≤ ‖x‖ₑ ^ 2} ∪
        ⋃ m, {x | c m ≤ ‖x - (V (N m)).starProjection x‖ₑ ^ 2} := by
      intro x hx
      simp only [K, Set.mem_compl_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
        Set.mem_iInter, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hx
      rcases hx with hx | ⟨m, hm⟩
      · left
        have h : ENNReal.ofReal ρ ≤ ‖x‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx.le
        exact pow_le_pow_left₀ zero_le h 2
      · right
        have h : ENNReal.ofReal (r m) ≤ ‖x - (V (N m)).starProjection x‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hm.le
        exact Set.mem_iUnion.2 ⟨m, pow_le_pow_left₀ zero_le h 2⟩
    calc μ Kᶜ ≤ μ ({x | cρ ≤ ‖x‖ₑ ^ 2} ∪
          ⋃ m, {x | c m ≤ ‖x - (V (N m)).starProjection x‖ₑ ^ 2}) := measure_mono hsub
      _ ≤ μ {x | cρ ≤ ‖x‖ₑ ^ 2} +
          ∑' m, μ {x | c m ≤ ‖x - (V (N m)).starProjection x‖ₑ ^ 2} :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
      _ ≤ ε / 2 + ε / 2 := by
          gcongr ?_ + ?_
          · exact (meas_ge_le_lintegral_div (by fun_prop) hcρ0 hcρtop).trans
              ((ENNReal.div_le_div_right (hbd μ hμ) _).trans hCρ)
          · refine (tsum_le_tsum fun m => ?_).trans hδsum.le
            calc μ {x | c m ≤ ‖x - (V (N m)).starProjection x‖ₑ ^ 2}
                ≤ (∫⁻ x, ‖x - (V (N m)).starProjection x‖ₑ ^ 2 ∂μ) / c m :=
                  meas_ge_le_lintegral_div
                    (by fun_prop : Continuous fun x : H =>
                      ‖x - (V (N m)).starProjection x‖ₑ ^ 2).measurable.aemeasurable
                    (hc0 m) (hctop m)
              _ ≤ δ m / c m := ENNReal.div_le_div_right (hN m μ hμ) _
              _ = (c m)⁻¹ * δ m := by rw [div_eq_mul_inv, mul_comm]
      _ = ε := ENNReal.add_halves ε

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
  classical
  set Y : ℕ → Ω → H := fun k ω => L (X k ω) with hYdef
  have hLm : Measurable L := L.continuous.measurable
  have hXL2 : ∀ k, MemLp (X k) 2 P := fun k => (hident k).memLp_iff.2 hL2
  have hYL2 : ∀ k, MemLp (Y k) 2 P := fun k => L.comp_memLp' (hXL2 k)
  have hYint : ∀ k, Integrable (Y k) P := fun k => (hYL2 k).integrable (by norm_num)
  have hYmean : ∀ k, ∫ ω, Y k ω ∂P = 0 := by
    intro k
    simp only [hYdef]
    rw [L.integral_comp_comm ((hXL2 k).integrable (by norm_num)), (hident k).integral_eq, hmean,
      map_zero]
  have hsq_int : ∀ k, Integrable (fun ω => ‖Y k ω‖ ^ 2) P :=
    fun k => (hYL2 k).integrable_norm_pow two_ne_zero
  have hsq : ∀ k, ∫ ω, ‖Y k ω‖ ^ 2 ∂P = ∫ ω, ‖Y 0 ω‖ ^ 2 ∂P := fun k =>
    (((hident k).comp hLm).comp (continuous_norm.pow 2).measurable).integral_eq
  have hinner_int : ∀ k l, Integrable (fun ω => ⟪Y k ω, Y l ω⟫) P := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      simpa [real_inner_self_eq_norm_sq] using hsq_int k
    · exact ((hindep.indepFun hkl).comp hLm hLm).integrable_bilin (hYint k) (hYint l)
        (innerSL ℝ)
  have hcross : ∀ k l, ∫ ω, ⟪Y k ω, Y l ω⟫ ∂P = if k = l then ∫ ω, ‖Y 0 ω‖ ^ 2 ∂P else 0 := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      simp [hsq k]
    · have h : ∫ ω, ⟪Y k ω, Y l ω⟫ ∂P = ⟪∫ ω, Y k ω ∂P, ∫ ω, Y l ω ∂P⟫ :=
        ((hindep.indepFun hkl).comp hLm hLm).integral_bilin (hYint k) (hYint l) (innerSL ℝ)
      simp only [hkl, ↓reduceIte]
      exact h.trans (by rw [hYmean k, hYmean l, inner_zero_left])
  have hE : ∫ ω, ‖∑ k ∈ Finset.range n, Y k ω‖ ^ 2 ∂P = n * ∫ ω, ‖Y 0 ω‖ ^ 2 ∂P := by
    have e1 : ∀ ω, ‖∑ k ∈ Finset.range n, Y k ω‖ ^ 2 =
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ⟪Y k ω, Y l ω⟫ := by
      intro ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
    simp_rw [e1]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hinner_int k l)]
    have e2 : ∀ k, ∫ ω, ∑ l ∈ Finset.range n, ⟪Y k ω, Y l ω⟫ ∂P =
        ∑ l ∈ Finset.range n, ∫ ω, ⟪Y k ω, Y l ω⟫ ∂P :=
      fun k => integral_finsetSum _ fun l _ => hinner_int k l
    simp_rw [e2, hcross, Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_range.1 hx), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hY0 : ∫⁻ ω, ‖L (X 0 ω)‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖Y 0 ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hsq_int 0) (ae_of_all _ fun ω => by positivity)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hS : ∀ ω, ‖L ((Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω)‖ₑ ^ 2 =
      ENNReal.ofReal ((n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, Y k ω‖ ^ 2) := by
    intro ω
    rw [map_smul, map_sum, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul,
      mul_pow, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hS]
  have hSL2 : MemLp (fun ω => ∑ k ∈ Finset.range n, Y k ω) 2 P :=
    memLp_finsetSum _ fun k _ => hYL2 k
  rw [← ofReal_integral_eq_lintegral_ofReal ((hSL2.integrable_norm_pow two_ne_zero).const_mul _)
    (ae_of_all _ fun ω => by positivity), integral_const_mul, hE, hY0, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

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
  set U : ℕ → Submodule ℝ H := fun N => Submodule.span ℝ
    (((Finset.range N).image d : Finset H) : Set H) with hU
  have hmono : Monotone U := by
    intro a b hab
    refine Submodule.span_mono ?_
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, lt_of_lt_of_le hk hab, rfl⟩
  have hdense : ⊤ ≤ (⨆ t, U t).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (hd.closure_range ▸ Set.mem_univ x)
    rintro _ ⟨k, rfl⟩
    refine Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ?_)
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨k, Nat.lt_succ_self k, rfl⟩
  have hlim : ∀ x : H, Tendsto (fun N => ‖x - (U N).starProjection x‖ₑ ^ 2) atTop (𝓝 0) := by
    intro x
    have h := Submodule.starProjection_tendsto_self U hmono x hdense
    have h2 : Tendsto (fun N => x - (U N).starProjection x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x)).sub h
    have h3 : Tendsto (fun N => ‖x - (U N).starProjection x‖ₑ) atTop (𝓝 0) := by
      have := (continuous_eNorm.tendsto (0 : H)).comp h2
      rwa [eNorm_zero] at this
    have := ((ENNReal.continuous_pow 2).tendsto 0).comp h3
    rwa [zero_pow two_ne_zero] at this
  have hbd : ∀ N x, ‖x - (U N).starProjection x‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 := by
    intro N x
    gcongr
    have h1 : ‖x - (U N).starProjection x‖ ≤ ‖x‖ := by
      rw [Submodule.starProjection_minimal]
      exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (0 : U N)).trans
        (by simp)
    simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using h1
  have := tendsto_lintegral_of_dominated_convergence (fun x => ‖x‖ₑ ^ 2)
    (F := fun N x => ‖x - (U N).starProjection x‖ₑ ^ 2) (f := fun _ => 0)
    (fun N => (by fun_prop : Continuous fun x : H =>
      ‖x - (U N).starProjection x‖ₑ ^ 2).measurable)
    (fun N => ae_of_all _ (hbd N)) hν (ae_of_all _ hlim)
  rw [lintegral_zero] at this
  exact this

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
`F = PiLp 2 (fun _ => H)` with the real inner product `re ⟪·,·⟫_𝕜` (as in
`InnerProductSpace.rclikeToReal`, but built on the given `NormedSpace ℝ H` to avoid a diamond, the
two real actions agreeing by `IsScalarTower`), `borel F`, and `e = PiLp.continuousLinearEquiv`
(identity on underlying functions; all norms on a finite product are equivalent). -/
theorem exists_realInnerProductSpace_equiv_pi {𝕜 : Type*} [RCLike 𝕜] {H : Type uH}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {ι : Type uι} [Fintype ι] :
    ∃ (F : Type (max uι uH)) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (_ : TopologicalSpace.SeparableSpace F) (_ : MeasurableSpace F)
      (_ : BorelSpace F), Nonempty ((ι → H) ≃L[ℝ] F) := by
  let iH : InnerProductSpace ℝ H :=
    { (inferInstance : NormedSpace ℝ H) with
      inner := fun x y => RCLike.re (inner 𝕜 x y)
      norm_sq_eq_re_inner := fun x => by simp
      conj_inner_symm := fun x y => by
        simp only [conj_trivial]
        exact inner_re_symm (𝕜 := 𝕜) y x
      add_left := fun x y z => by simp only [inner_add_left, map_add]
      smul_left := fun x y r => by
        simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜) r x, inner_smul_left, conj_trivial,
          RCLike.conj_ofReal, RCLike.re_ofReal_mul] }
  let F := PiLp 2 (fun _ : ι => H)
  let mF : MeasurableSpace F := borel F
  have bF : BorelSpace F := ⟨rfl⟩
  let e : F ≃L[ℝ] (ι → H) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)
  have sF : TopologicalSpace.SeparableSpace F :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  exact ⟨F, inferInstance, inferInstance, inferInstance, sF, mF, bF, ⟨e.symm⟩⟩

/-- Covariance on the dual under a continuous linear map (B.I7.2 helper):
`Cov_{A_# μ}(ℓ₁, ℓ₂) = Cov_μ(ℓ₁ ∘ A, ℓ₂ ∘ A)` for `μ` with finite second moment. -/
theorem covarianceBilinDual_map_clm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (A : E →L[ℝ] F) (ℓ₁ ℓ₂ : StrongDual ℝ F) :
    covarianceBilinDual (μ.map A) ℓ₁ ℓ₂ = covarianceBilinDual μ (ℓ₁.comp A) (ℓ₂.comp A) := by
  have hA : Measurable A := A.continuous.measurable
  have hμA : MemLp id 2 (μ.map A) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hA.aemeasurable).2 (A.comp_memLp' hμ)
  rw [covarianceBilinDual_apply hμA, covarianceBilinDual_apply hμ,
    integral_map hA.aemeasurable (by fun_prop), integral_map hA.aemeasurable (by fun_prop),
    integral_map hA.aemeasurable (by fun_prop)]
  rfl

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
  have hes : Measurable e.symm := e.symm.continuous.measurable
  have he : Measurable e := e.continuous.measurable
  let γ : ProbabilityMeasure E :=
    ⟨(γ' : Measure F).map e.symm, inferInstance⟩
  have hγ : (γ : Measure E) = (γ' : Measure F).map e.symm := rfl
  have hγ'2 : MemLp id 2 (γ' : Measure F) := IsGaussian.memLp_id _ 2 (by simp)
  have hX2 : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 0).aemeasurable).2 hL2
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [hγ]
    exact isGaussian_map_equiv (μ := (γ' : Measure F)) e.symm
  · rw [hγ, integral_map hes.aemeasurable (by fun_prop)]
    rw [e.symm.integral_comp_comm, hm, map_zero]
  · refine ContinuousLinearMap.ext fun ℓ₁ => ContinuousLinearMap.ext fun ℓ₂ => ?_
    have hmap : P.map (fun ω => e (X 0 ω)) = (P.map (X 0)).map (e : E →L[ℝ] F) := by
      rw [Measure.map_map (e : E →L[ℝ] F).continuous.measurable (hmeas 0)]
      rfl
    have hdual : ∀ ℓ : StrongDual ℝ E, ℓ.comp (e.symm : F →L[ℝ] E) =
        InnerProductSpace.toDualMap ℝ F
          ((InnerProductSpace.toDual ℝ F).symm (ℓ.comp (e.symm : F →L[ℝ] E))) := by
      intro ℓ
      ext y
      simp [InnerProductSpace.toDual_symm_apply]
    have h1 := congrArg (fun B => B ((InnerProductSpace.toDual ℝ F).symm
      (ℓ₁.comp (e.symm : F →L[ℝ] E))) ((InnerProductSpace.toDual ℝ F).symm
      (ℓ₂.comp (e.symm : F →L[ℝ] E)))) hc
    simp only [covarianceBilin_eq_covarianceBilinDual, ← hdual] at h1
    rw [hγ, show ((γ' : Measure F).map e.symm) = (γ' : Measure F).map (e.symm : F →L[ℝ] E)
      from rfl, covarianceBilinDual_map_clm hγ'2, h1, hmap, covarianceBilinDual_map_clm hX2]
    have hc' : ∀ ℓ : StrongDual ℝ E, (ℓ.comp (e.symm : F →L[ℝ] E)).comp (e : E →L[ℝ] F) = ℓ :=
      fun ℓ => ContinuousLinearMap.ext fun x => by simp
    rw [hc', hc']
  · have h2 := ht.continuous_comp e.symm.continuous
    refine ⟨fun n => ((Finset.measurable_sum _ fun k _ => hmeas k).const_smul _).aemeasurable,
      aemeasurable_id, ?_⟩
    convert h2.tendsto using 3 with n
    · congr 1
      funext ω
      simp [map_sum, map_smul]
    · rw [hγ, Measure.map_id]
      rfl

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

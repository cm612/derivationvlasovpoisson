module

public import RieszChaos.ProofsB.E3.RowPkernel
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPairCore
public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal
public import RieszChaos.ProofsB.ExactCoulombLeadingDefs
public import RieszChaos.Setting.Empirical
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Helpers for the finite-dimensional Gaussian limit (Gau step 2a)

Uniform row bound `∫ P_t(z,·)² ≤ C² t (1 + ℓ_N)`, growth of `ℓ_N = softLogScale σ N`,
and the cutoff kernel family used in `gau_fdd`. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- `ℓ_N = σ log N` for `N ≥ 1`. -/
lemma gau_softLogScale_eq (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    softLogScale σ N = σ * Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold softLogScale softCutoffScale
  rw [one_div, Real.rpow_neg hN0.le, inv_inv, Real.log_rpow hN0]

/-- `ℓ_N → ∞` for `σ > 0`. -/
lemma gau_tendsto_softLogScale {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => σ * Real.log N) atTop atTop :=
    Tendsto.const_mul_atTop hσ
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [gau_softLogScale_eq σ hN]

/-- Uniform row bound for the kernels `P_N,t = Pkernel N 0 t`, `t ∈ [0,T]`. -/
theorem gau_pkernel_row_sq_le (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hσ : 0 < σ)
    (hTpos : 0 < T)
    (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Phase,
      ∫ z', (D.ops.Pkernel N 0 t z z') ^ 2 ∂(vlasovMeasure f 0) ≤
        C ^ 2 * (t * (1 + softLogScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := eq_softgrad_row_Pkernel D hTpos hT
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN
  intro t ht z
  have h0T0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, (hTpos.trans_le hT).le⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  have hP0 : ∀ z z' : Phase, D.ops.Pkernel N 0 0 z z' = 0 :=
    ec_Pkernel_diagonal_zero D hN h0T0
  have hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N 0 0 t) ≤
      C * min (Real.sqrt ((t - 0) * (1 + Real.log (1 / softCutoffScale σ N))))
        ((t - 0) / Real.sqrt (softCutoffScale σ N)) :=
    hCN 0 ⟨le_rfl, hTpos.le⟩ 0 ⟨le_rfl, hTpos.le⟩ t ⟨ht.1, ht.2⟩
  have hw : SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N 0 0 t) z ≤
      rowSupL2 (vlasovMeasure f 0) (qKernelD D N 0 0 t) :=
    qKernelD_rowL2_le_rowSupL2 D hN h0T0 h0T0 htT0 z
  have hq : ∫ z', (D.ops.Pkernel N 0 t z z') ^ 2 ∂(vlasovMeasure f 0) =
      (SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N 0 0 t) z) ^ 2 := by
    unfold SoftGrad.rowL2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    congr 1
    funext z'
    simp [qKernelD, hP0]
  have hle : SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N 0 0 t) z ≤
      C * Real.sqrt ((t - 0) * (1 + Real.log (1 / softCutoffScale σ N))) :=
    hw.trans (hrow.trans (by
      have := min_le_left (Real.sqrt ((t - 0) * (1 + Real.log (1 / softCutoffScale σ N))))
        ((t - 0) / Real.sqrt (softCutoffScale σ N))
      exact mul_le_mul_of_nonneg_left this hC0))
  have hnn : 0 ≤ SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N 0 0 t) z :=
    Real.sqrt_nonneg _
  rw [hq]
  have hsq := pow_le_pow_left₀ hnn hle 2
  have hℓ : 0 ≤ softLogScale σ N := by
    rw [gau_softLogScale_eq σ hN]
    exact mul_nonneg hσ.le (Real.log_nonneg (by exact_mod_cast hN))
  have hX : 0 ≤ (t - 0) * (1 + Real.log (1 / softCutoffScale σ N)) :=
    mul_nonneg (by linarith [ht.1]) (by change 0 ≤ 1 + softLogScale σ N; linarith)
  rw [mul_pow, Real.sq_sqrt hX] at hsq
  have hlog : Real.log (1 / softCutoffScale σ N) = softLogScale σ N := rfl
  rw [hlog, sub_zero] at hsq
  exact hsq

/-! ### Kernel family with cutoff, observable identities -/

lemma gau_pairAvg_div {N : ℕ} (K : Phase → Phase → ℝ) (c : ℝ) (Z : Config N) :
    pairKernelAverage (fun z z' => K z z' / c) Z = pairKernelAverage K Z / c := by
  have key : ∀ i j : Fin N, (if i < j then K (Z i) (Z j) / c else 0) =
      (if i < j then K (Z i) (Z j) else 0) / c := fun i j => by
    split_ifs <;> simp
  unfold pairKernelAverage
  simp only [key, ← Finset.sum_div]
  ring

/-- The cutoff kernel family: `H (inl i) N = -P_{N,t_i}/√ℓ_N`, `H (inr j) N = -P_{N,u_j/ℓ_N}`
for `N ≥ N₀`, and `0` below `N₀`. -/
noncomputable def gauH (D : ExactCoulombSetup σ T0 χ f) {T M : ℝ} {d k : ℕ}
    (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M) (N₀ N : ℕ) :
    Fin d ⊕ Fin k → Phase → Phase → ℝ
  | Sum.inl i => fun z z' =>
      if N₀ ≤ N then -D.ops.Pkernel N 0 (g i).1 z z' / Real.sqrt (softLogScale σ N) else 0
  | Sum.inr j => fun z z' =>
      if N₀ ≤ N then -D.ops.Pkernel N 0 ((g' j).1 / softLogScale σ N) z z' else 0

lemma gau_scaled_eq (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (Z : Config N) :
    exactCoulombLeadingScaledAt D N t Z =
      pairKernelAverage (fun z z' => -D.ops.Pkernel N 0 t z z' / Real.sqrt (softLogScale σ N)) Z +
        (exactCoulombLeadingMass D N t - softLogScale σ N * softBeta f t) /
          Real.sqrt (softLogScale σ N) := by
  rw [gau_pairAvg_div (fun z z' => -D.ops.Pkernel N 0 t z z') _ Z]
  unfold exactCoulombLeadingScaledAt
  rw [exactCoulombLeadingTerm_eq_add]
  unfold exactCoulombLeadingBN
  ring

lemma gau_initial_eq (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (u : ℝ) (Z : Config N) :
    exactCoulombLeadingInitialLayerAt D N u Z =
      pairKernelAverage (fun z z' => -D.ops.Pkernel N 0 (u / softLogScale σ N) z z') Z +
        exactCoulombLeadingMass D N (u / softLogScale σ N) := by
  unfold exactCoulombLeadingInitialLayerAt
  rw [exactCoulombLeadingTerm_eq_add]
  rfl

/-! ### Measure-theoretic helpers -/

/-- Iterated integral over `μ ⊗ μ` of a bounded jointly measurable kernel. -/
lemma gau_integral_iter_prod {μ : Measure Phase} [IsProbabilityMeasure μ]
    {F : Phase → Phase → ℝ} (hF : Measurable (fun p : Phase × Phase => F p.1 p.2)) {c : ℝ}
    (hb : ∀ x y, |F x y| ≤ c) :
    ∫ x, ∫ y, F x y ∂μ ∂μ = ∫ p, F p.1 p.2 ∂(μ.prod μ) := by
  have hint : Integrable (fun p : Phase × Phase => F p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hF.aestronglyMeasurable c
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hb p.1 p.2)
  exact (integral_prod _ hint).symm

/-- Centring is preserved by `K ↦ -K / c`. -/
lemma gau_centred_neg_div {μ : Measure Phase} {K : Phase → Phase → ℝ} (c : ℝ)
    (hK : IsSeparatelyCentredKernel μ K) :
    IsSeparatelyCentredKernel μ (fun z z' => -K z z' / c) := by
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · simp [integral_div, integral_neg, hK.1 z]
  · simp [integral_div, integral_neg, hK.2 z']

lemma gau_centred_zero {μ : Measure Phase} :
    IsSeparatelyCentredKernel μ (fun _ _ : Phase => (0 : ℝ)) :=
  ⟨fun _ => by simp, fun _ => by simp⟩

/-- Measurability of `Pkernel N 0 t` for times in `[0,T0]`. -/
lemma gau_pkernel_meas (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => D.ops.Pkernel N 0 t p.1 p.2) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  exact (D.ops.Pkernel_phase_contDiff N 0 h0 t ht).continuous.measurable

/-- Convergence in distribution is preserved under eventual a.e. equality of the
observables (the sequences need only agree eventually). -/
theorem gau_tid_congr_ev {Ω E Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [TopologicalSpace E]
    [AddCommMonoid E] [OpensMeasurableSpace E] {X Y : ℕ → Ω → E} {Z : Ω' → E}
    {μs : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μs n)] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] (hXY : ∀ᶠ n in atTop, X n =ᵐ[μs n] Y n)
    (hYm : ∀ n, AEMeasurable (Y n) (μs n))
    (h : TendstoInDistribution X atTop Z μs μ') :
    TendstoInDistribution Y atTop Z μs μ' where
  forall_aemeasurable := hYm
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    refine h.tendsto.congr' ?_
    filter_upwards [hXY] with n hn
    simp only [Measure.toProbabilityMeasure_inj]
    exact Measure.map_congr hn

end RieszChaos.ProofsB

module

public import RieszChaos.Soft.TheoremSoft
public import RieszChaos.ProofsB.SoftReverse.SfcBeta
public import RieszChaos.ProofsB.VarCor.VarCorGauss
public import RieszChaos.ProofsB.VarCor.VarCorSeq

/-! # Analytic helpers for the soft law (`theo:soft`, TeX 3043-3045) -/

@[expose] public section
open MeasureTheory Filter Set Topology

namespace RieszChaos.ProofsB

lemma vcor_Phi_mono : Monotone standardNormalCDF := ProbabilityTheory.monotone_cdf (ProbabilityTheory.gaussianReal 0 1)

lemma vcor_Phi_lt_one (M : ℝ) : standardNormalCDF M < 1 :=
  lt_of_lt_of_le (vcor_stdCDF_strictMono (lt_add_one M))
    (ProbabilityTheory.cdf_le_one (ProbabilityTheory.gaussianReal 0 1) (M + 1))

lemma vcor_Phi_zero : standardNormalCDF 0 = 1 / 2 := by
  have h := vcor_stdCDF_neg 0
  rw [neg_zero] at h
  linarith

/-- `2Φ(z_N) - 1 → 0` for nonnegative `z_N` iff `z_N → 0`. -/
lemma vcor_twoPhi_zero_iff {z : ℕ → ℝ} (hz : ∀ N, 0 ≤ z N) :
    Tendsto (fun N => 2 * standardNormalCDF (z N) - 1) atTop (𝓝 0) ↔
      Tendsto z atTop (𝓝 0) := by
  constructor
  · intro hT
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hg : 0 < 2 * standardNormalCDF ε - 1 := vcor_tv_pos hε
    filter_upwards [Metric.tendsto_nhds.1 hT _ hg] with N hN
    rw [Real.dist_eq, sub_zero] at hN ⊢
    rw [abs_of_nonneg (hz N)]
    rw [abs_lt] at hN
    by_contra hcon
    push_neg at hcon
    have h1 := vcor_Phi_mono hcon
    linarith [hN.2]
  · intro hz0
    have hcont : Continuous (fun y : ℝ => 2 * standardNormalCDF y - 1) :=
      (continuous_const.mul vcor_phi_continuous).sub continuous_const
    have h' : Tendsto (fun N => 2 * standardNormalCDF (z N) - 1) atTop
        (𝓝 (2 * standardNormalCDF 0 - 1)) := (hcont.tendsto 0).comp hz0
    have hval : (2 * standardNormalCDF 0 - 1 : ℝ) = 0 := by
      rw [vcor_Phi_zero]
      norm_num
    rw [hval] at h'
    exact h'

/-- `2Φ(z_N) - 1 → 1` for nonnegative `z_N` iff `z_N → ∞`. -/
lemma vcor_twoPhi_one_iff {z : ℕ → ℝ} (hz : ∀ N, 0 ≤ z N) :
    Tendsto (fun N => 2 * standardNormalCDF (z N) - 1) atTop (𝓝 1) ↔
      Tendsto z atTop atTop := by
  constructor
  · intro hT
    rw [tendsto_atTop]
    intro M
    have hlt : 2 * standardNormalCDF M - 1 < 1 := by linarith [vcor_Phi_lt_one M]
    filter_upwards [(tendsto_order.1 hT).1 _ hlt] with N hN
    by_contra hcon
    push_neg at hcon
    have h1 := vcor_Phi_mono (le_of_lt hcon)
    linarith [hN]
  · intro hz0
    have hΦ : Tendsto (fun N => standardNormalCDF (z N)) atTop (𝓝 1) :=
      (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).comp hz0
    have h := (hΦ.const_mul 2).sub_const 1
    have hv : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [hv] at h
    exact h

/-- `√u_N → 0` iff `u_N → 0` for nonnegative `u_N`. -/
lemma vcor_sqrt_zero_iff {u : ℕ → ℝ} (hu : ∀ N, 0 ≤ u N) :
    Tendsto (fun N => Real.sqrt (u N)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 0) := by
  constructor
  · intro h
    have h2 : Tendsto (fun N => Real.sqrt (u N) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := h.pow 2
    rw [zero_pow two_ne_zero] at h2
    exact h2.congr (fun N => Real.sq_sqrt (hu N))
  · intro h
    have h' := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at h'
    exact h'

/-- If `|a_N - b_N| ≤ ε` eventually for every `ε > 0`, then `a_N - b_N → 0`. -/
lemma vcor_close_tendsto {a b : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, |a N - b N| ≤ ε) :
    Tendsto (fun N => a N - b N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with N hN
  rw [Real.dist_eq, sub_zero]
  linarith

/-- Limits to a finite value transfer between two sequences which are uniformly close. -/
lemma vcor_close_iff {a b : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, |a N - b N| ≤ ε) (L : ℝ) :
    Tendsto a atTop (𝓝 L) ↔ Tendsto b atTop (𝓝 L) := by
  have hd := vcor_close_tendsto h
  constructor
  · intro ha
    have h' := ha.sub hd
    rw [sub_zero] at h'
    exact h'.congr (fun N => by ring)
  · intro hb
    have h' := hb.add hd
    rw [add_zero] at h'
    exact h'.congr (fun N => by ring)

/-- The scale `ℓ_N = log(1/d_N)` equals `σ log N` for `N ≥ 1`. -/
lemma vcor_logScale (σ : ℝ) {N : ℕ} (hN : 0 < N) :
    softLogScale σ N = σ * Real.log N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold softLogScale softCutoffScale
  rw [one_div, Real.log_inv, Real.log_rpow hN']
  ring

/-- Linear two-sided bounds `c t ≤ β(t) ≤ C t` on `[0,T]`, from continuity and positivity of
the Landau coefficient `I_s` on the compact interval. -/
lemma vcor_beta_linear {T0 T : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (hT : 0 < T) (hTT0 : T ≤ T0) :
    ∃ c C : ℝ, 0 < c ∧ ∀ t ∈ Icc (0 : ℝ) T, c * t ≤ softBeta f t ∧ softBeta f t ≤ C * t := by
  have hT0 : 0 < T0 := lt_of_lt_of_le hT hTT0
  have hsub : Icc (0 : ℝ) T ⊆ softTimeInterval T0 := fun s hs => ⟨hs.1, hs.2.trans hTT0⟩
  have hcont : ContinuousOn (landauCoefficient f) (Icc (0 : ℝ) T) :=
    (sfc_landau_continuousOn hf hT0).mono hsub
  have hne : (Icc (0 : ℝ) T).Nonempty := nonempty_Icc.2 hT.le
  obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨s1, hs1, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hpos : 0 < landauCoefficient f s0 := landauCoefficient_pos hf (hsub hs0)
  have hmin' := isMinOn_iff.1 hmin
  have hmax' := isMaxOn_iff.1 hmax
  refine ⟨Real.pi * landauCoefficient f s0, Real.pi * landauCoefficient f s1,
    mul_pos Real.pi_pos hpos, fun t ht => ?_⟩
  have htI : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hint : IntervalIntegrable (landauCoefficient f) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hcont.mono htI
  have hlow : landauCoefficient f s0 * t ≤ ∫ s in (0 : ℝ)..t, landauCoefficient f s := by
    have h1 := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hint
      (fun s hs => hmin' s (htI hs))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    linarith
  have hup : ∫ s in (0 : ℝ)..t, landauCoefficient f s ≤ landauCoefficient f s1 * t := by
    have h1 := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
      (fun s hs => hmax' s (htI hs))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    linarith
  unfold softBeta
  constructor
  · have := mul_le_mul_of_nonneg_left hlow Real.pi_pos.le
    linarith
  · have := mul_le_mul_of_nonneg_left hup Real.pi_pos.le
    linarith

end RieszChaos.ProofsB

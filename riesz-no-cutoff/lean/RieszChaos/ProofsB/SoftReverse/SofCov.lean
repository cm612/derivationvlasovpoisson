module

public import RieszChaos.ProofsB.SoftReverse.SofAnalysis
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Measures

/-!
# Covariance limits from the forward input (`sof_process_limit`)

For the two-point kernels `A N t` of `SofForwardInput`, the normalised
covariances `∫∫ A_t A_u / ℓ_N`, `∫∫ A_{u/ℓ} A_{u'/ℓ}` and the cross
terms `∫∫ A_t A_{u/ℓ} / √ℓ_N` have the limits used by the Gaussian
limit theorem (TeX covariance computations).
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- The iterated covariance `∫∫ A_t A_u dμ dμ` of the kernels. -/
noncomputable def sofCovK (A : ℕ → ℝ → Phase → Phase → ℝ) (f : ℝ → Phase → ℝ)
    (N : ℕ) (t u : ℝ) : ℝ :=
  ∫ z, ∫ w, A N t z w * A N u z w ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)

/-- Tendsto from a uniform eventual bound. -/
lemma sof_tendsto_of_ev {F : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, |F N - L| ≤ ε) :
    Tendsto F atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (by linarith)] with N hN
  rw [Real.dist_eq]
  linarith

/-- Fixed-time covariance: `∫∫ A_t A_u / ℓ_N → 4 β(t ∧ u)`. -/
theorem sof_cov_fixed {σ T : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ} (hσ : 0 < σ)
    {A : ℕ → ℝ → Phase → Phase → ℝ}
    (hcov : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      |∫ z, ∫ w, A N t z w * A N u z w ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        - 4 * softLogScale σ N * softBeta f (min t u)|
        ≤ C * min t u * (1 + |Real.log (min t u)|))
    {t u : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T) :
    Tendsto (fun N : ℕ => sofCovK A f N t u / softLogScale σ N) atTop
      (𝓝 (4 * softBeta f (min t u))) := by
  apply sof_tendsto_of_ev
  intro ε hε
  have hℓ := tendsto_softLogScale_atTop hσ
  have hc : Tendsto (fun N : ℕ => C * min t u * (1 + |Real.log (min t u)|)
      / softLogScale σ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓ
  filter_upwards [hc.eventually (gt_mem_nhds hε), eventually_ge_atTop N₀,
    hℓ.eventually_gt_atTop 0] with N hcN hN hpos
  have hb : |sofCovK A f N t u - 4 * softLogScale σ N * softBeta f (min t u)|
      ≤ C * min t u * (1 + |Real.log (min t u)|) := hcov N hN t ht u hu
  have e : sofCovK A f N t u / softLogScale σ N - 4 * softBeta f (min t u)
      = (sofCovK A f N t u - 4 * softLogScale σ N * softBeta f (min t u))
        / softLogScale σ N := by
    field_simp
  rw [e, abs_div, abs_of_pos hpos]
  exact (div_le_div_of_nonneg_right hb hpos.le).trans hcN.le

/-- Initial-layer covariance: `∫∫ A_{u/ℓ} A_{u'/ℓ} → 4 κ (u ∧ u')`. -/
theorem sof_cov_layer {σ T0 M T : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hσ : 0 < σ) (hM : 0 < M) (hC : 0 ≤ C)
    {A : ℕ → ℝ → Phase → Phase → ℝ}
    (hTM : ∀ᶠ N : ℕ in atTop, M / softLogScale σ N ≤ T)
    (hcov : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      |∫ z, ∫ w, A N t z w * A N u z w ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        - 4 * softLogScale σ N * softBeta f (min t u)|
        ≤ C * min t u * (1 + |Real.log (min t u)|))
    {u u' : ℝ} (hu : u ∈ Icc (0:ℝ) M) (hu' : u' ∈ Icc (0:ℝ) M) :
    Tendsto (fun N : ℕ => sofCovK A f N (u / softLogScale σ N) (u' / softLogScale σ N)) atTop
      (𝓝 (4 * softKappa f * min u u')) := by
  apply sof_tendsto_of_ev
  intro ε hε
  have hℓ := tendsto_softLogScale_atTop hσ
  have hv : min u u' ∈ Icc (0:ℝ) M :=
    ⟨le_min hu.1 hu'.1, (min_le_left _ _).trans hu.2⟩
  have hη : 0 < ε / (8 * (C + 1)) := by positivity
  obtain ⟨δ, hδ, hg⟩ := sof_tlog_small hη
  have hlayer := sof_layer_beta_unif hf hT0 hσ hM (ε := ε / 8) (by positivity)
  filter_upwards [hlayer, hℓ.eventually_ge_atTop (M / δ + 1), eventually_ge_atTop N₀,
    hℓ.eventually_ge_atTop 1, hTM] with N hlN hNℓ hN hge1 hMTN
  have hpos : 0 < softLogScale σ N := by linarith
  have hmin : min (u / softLogScale σ N) (u' / softLogScale σ N)
      = min u u' / softLogScale σ N := min_div_div_right hpos.le u u'
  have hm0 : 0 ≤ min u u' / softLogScale σ N := div_nonneg (le_min hu.1 hu'.1) hpos.le
  have hmδ : min u u' / softLogScale σ N < δ := by
    have h1 : M / δ < softLogScale σ N := by linarith
    have h2 : M < softLogScale σ N * δ := (div_lt_iff₀ hδ).1 h1
    rw [div_lt_iff₀ hpos]
    nlinarith [hv.2]
  have hgm := hg _ hm0 hmδ
  have hu_mem : u / softLogScale σ N ∈ Icc (0:ℝ) T :=
    ⟨div_nonneg hu.1 hpos.le, (div_le_div_of_nonneg_right hu.2 hpos.le).trans hMTN⟩
  have hu'_mem : u' / softLogScale σ N ∈ Icc (0:ℝ) T :=
    ⟨div_nonneg hu'.1 hpos.le, (div_le_div_of_nonneg_right hu'.2 hpos.le).trans hMTN⟩
  have hb : |sofCovK A f N (u / softLogScale σ N) (u' / softLogScale σ N)
      - 4 * softLogScale σ N * softBeta f (min u u' / softLogScale σ N)|
      ≤ C * (min u u' / softLogScale σ N) * (1 + |Real.log (min u u' / softLogScale σ N)|) := by
    have h := hcov N hN _ hu_mem _ hu'_mem
    rw [hmin] at h
    exact h
  have hCg : C * (min u u' / softLogScale σ N) * (1 + |Real.log (min u u' / softLogScale σ N)|)
      ≤ ε / 8 := by
    rw [mul_assoc C]
    have h1 : C * ((min u u' / softLogScale σ N) * (1 + |Real.log (min u u' / softLogScale σ N)|))
        ≤ C * (ε / (8 * (C + 1))) := mul_le_mul_of_nonneg_left hgm.le hC
    have h2 : C * (ε / (8 * (C + 1))) + ε / (8 * (C + 1)) = ε / 8 := by
      field_simp
    nlinarith [hη]
  have e : sofCovK A f N (u / softLogScale σ N) (u' / softLogScale σ N)
      - 4 * softKappa f * min u u'
      = (sofCovK A f N (u / softLogScale σ N) (u' / softLogScale σ N)
          - 4 * softLogScale σ N * softBeta f (min u u' / softLogScale σ N))
        + 4 * (softLogScale σ N * softBeta f (min u u' / softLogScale σ N) - softKappa f * min u u')
      := by ring
  rw [e]
  have hlN' := hlN (min u u') hv
  calc |(sofCovK A f N (u / softLogScale σ N) (u' / softLogScale σ N)
          - 4 * softLogScale σ N * softBeta f (min u u' / softLogScale σ N))
        + 4 * (softLogScale σ N * softBeta f (min u u' / softLogScale σ N) - softKappa f * min u u')|
      ≤ |sofCovK A f N (u / softLogScale σ N) (u' / softLogScale σ N)
          - 4 * softLogScale σ N * softBeta f (min u u' / softLogScale σ N)|
        + |4 * (softLogScale σ N * softBeta f (min u u' / softLogScale σ N) - softKappa f * min u u')| :=
        abs_add_le _ _
    _ ≤ ε / 8 + 4 * (ε / 8) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        exact add_le_add (hb.trans hCg) (by linarith)
    _ ≤ ε := by linarith

/-- Mixed covariance: `∫∫ A_t A_{u/ℓ} / √ℓ → 0`. -/
theorem sof_cov_cross {σ T0 T M : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hσ : 0 < σ) (hM : 0 < M) (hC : 0 ≤ C)
    (hTM : ∀ᶠ N : ℕ in atTop, M / softLogScale σ N ≤ T)
    {A : ℕ → ℝ → Phase → Phase → ℝ}
    (hcov : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      |∫ z, ∫ w, A N t z w * A N u z w ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        - 4 * softLogScale σ N * softBeta f (min t u)|
        ≤ C * min t u * (1 + |Real.log (min t u)|))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {u : ℝ} (hu : u ∈ Icc (0:ℝ) M) :
    Tendsto (fun N : ℕ => sofCovK A f N t (u / softLogScale σ N) / Real.sqrt (softLogScale σ N))
      atTop (𝓝 0) := by
  have hℓ := tendsto_softLogScale_atTop hσ
  have hsq : Tendsto (fun N : ℕ => Real.sqrt (softLogScale σ N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hℓ
  obtain ⟨δ, hδ, -, hlin⟩ := sof_beta_lin hf hT0 (ε := 1) one_pos
  have hD : Tendsto (fun N : ℕ => (C * (2 + T + T ^ 2) + 4 * (|softKappa f| + 1) * M)
      / Real.sqrt (softLogScale σ N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  apply sof_tendsto_of_ev
  intro ε hε
  filter_upwards [hD.eventually (gt_mem_nhds hε), eventually_ge_atTop N₀,
    hℓ.eventually_ge_atTop (M / δ + 1), hℓ.eventually_ge_atTop 1, hTM] with N hDN hN hNδ hge1 hMTN
  have hpos : 0 < softLogScale σ N := by linarith
  have hs0 : 0 ≤ u / softLogScale σ N := div_nonneg hu.1 hpos.le
  have hsT : u / softLogScale σ N ∈ Icc (0:ℝ) T :=
    ⟨hs0, (div_le_div_of_nonneg_right hu.2 hpos.le).trans hMTN⟩
  have hsδ : u / softLogScale σ N < δ := by
    have h1 : M / δ < softLogScale σ N := by linarith
    have h2 : M < softLogScale σ N * δ := (div_lt_iff₀ hδ).1 h1
    rw [div_lt_iff₀ hpos]
    nlinarith [hu.2]
  have hm0 : 0 ≤ min t (u / softLogScale σ N) := le_min ht.1 hs0
  have hmT : min t (u / softLogScale σ N) ≤ T := (min_le_left _ _).trans ht.2
  have hmδ : min t (u / softLogScale σ N) < δ := (min_le_right _ _).trans_lt hsδ
  have hb := hcov N hN t ht _ hsT
  have hg : C * min t (u / softLogScale σ N) * (1 + |Real.log (min t (u / softLogScale σ N))|)
      ≤ C * (2 + T + T ^ 2) := by
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (sof_tlog_bound hm0 hmT) hC
  have hl := hlin _ hm0 hmδ
  have hβ : |softBeta f (min t (u / softLogScale σ N))|
      ≤ (|softKappa f| + 1) * min t (u / softLogScale σ N) := by
    have h1 := abs_add_le (softBeta f (min t (u / softLogScale σ N))
      - softKappa f * min t (u / softLogScale σ N)) (softKappa f * min t (u / softLogScale σ N))
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hm0] at h1
    nlinarith [hl, h1]
  have hℓm : softLogScale σ N * min t (u / softLogScale σ N) ≤ M := by
    calc softLogScale σ N * min t (u / softLogScale σ N)
        ≤ softLogScale σ N * (u / softLogScale σ N) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      _ = u := by field_simp
      _ ≤ M := hu.2
  have hK : |sofCovK A f N t (u / softLogScale σ N)|
      ≤ C * (2 + T + T ^ 2) + 4 * (|softKappa f| + 1) * M := by
    have hb' : |sofCovK A f N t (u / softLogScale σ N)
        - 4 * softLogScale σ N * softBeta f (min t (u / softLogScale σ N))|
        ≤ C * (2 + T + T ^ 2) := hb.trans hg
    have hsum := abs_add_le (sofCovK A f N t (u / softLogScale σ N)
        - 4 * softLogScale σ N * softBeta f (min t (u / softLogScale σ N)))
        (4 * softLogScale σ N * softBeta f (min t (u / softLogScale σ N)))
    rw [sub_add_cancel] at hsum
    have h4 : |4 * softLogScale σ N * softBeta f (min t (u / softLogScale σ N))|
        ≤ 4 * (|softKappa f| + 1) * M := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
        abs_of_pos hpos]
      have hβ' := mul_le_mul_of_nonneg_left hβ (by positivity : (0:ℝ) ≤ 4 * softLogScale σ N)
      have : 4 * softLogScale σ N * ((|softKappa f| + 1) * min t (u / softLogScale σ N))
          = 4 * (|softKappa f| + 1) * (softLogScale σ N * min t (u / softLogScale σ N)) := by ring
      nlinarith [hℓm, hβ', this, abs_nonneg (softKappa f)]
    linarith
  have hfin : |sofCovK A f N t (u / softLogScale σ N) / Real.sqrt (softLogScale σ N)|
      ≤ (C * (2 + T + T ^ 2) + 4 * (|softKappa f| + 1) * M) / Real.sqrt (softLogScale σ N) := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _)
  rw [sub_zero]
  exact hfin.trans hDN.le

end RieszChaos.ProofsB

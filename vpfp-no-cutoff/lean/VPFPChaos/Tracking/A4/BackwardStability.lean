module

public import VPFPChaos.Tracking.A4.FlowAdapter
public import VPFPChaos.Tracking.S2.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A4 support: backward stability (antilipschitz) of the reference endpoint map

For two solutions of the reference equation on `[s,t]` driven by the same noise path,
the difference of the initial phases is controlled by the terminal difference through
a backward Grönwall inequality.  This yields the antilipschitz estimate
`‖z₁-z₂‖ ≤ 2 exp((1+C₀)T) ‖endpoint(z₁)-endpoint(z₂)‖`, needed for the preimage volume
bound of the fixed-noise flow without spatial `C¹`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Backward stability of two reference trajectories with the same noise. -/
lemma trkA4_backward_diff_le {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (z₁ z₂ : Phase) :
    ‖z₁ - z₂‖ ≤ 2 * Real.exp ((1 + C₀) * T) *
      ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ := by
  classical
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst
  let γ : ℝ → Phase := Φ s t z₁ p
  let γ' : ℝ → Phase := Φ s t z₂ p
  have hγ : trkA4_IsRefFrom ν E s t z₁ p γ := hΦ.isRefFrom s t hs hst htT z₁ p
  have hγ' : trkA4_IsRefFrom ν E s t z₂ p γ' := hΦ.isRefFrom s t hs hst htT z₂ p
  have hcont_γ : ContinuousOn γ (Icc s t) := hγ.continuousOn
  have hcont_γ' : ContinuousOn γ' (Icc s t) := hγ'.continuousOn
  let f : ℝ → ℝ := fun r => ‖(γ r).1 - (γ' r).1‖
  let g : ℝ → ℝ := fun r => ‖(γ r).2 - (γ' r).2‖
  let h : ℝ → ℝ := fun r => f r + g r
  have hcont_f : ContinuousOn f (Icc s t) :=
    continuous_norm.comp_continuousOn
      ((continuous_fst.comp_continuousOn hcont_γ).sub
        (continuous_fst.comp_continuousOn hcont_γ'))
  have hcont_g : ContinuousOn g (Icc s t) :=
    continuous_norm.comp_continuousOn
      ((continuous_snd.comp_continuousOn hcont_γ).sub
        (continuous_snd.comp_continuousOn hcont_γ'))
  have hcont_h : ContinuousOn h (Icc s t) := hcont_f.add hcont_g
  -- integral formulas from any r in [s,t] to t
  have hVformula : ∀ r ∈ Icc s t,
      (γ r).2 - (γ' r).2 =
        ((γ t).2 - (γ' t).2) -
          ∫ τ in r..t, (E τ (γ τ).1 - E τ (γ' τ).1) := by
    intro r hr
    have hr0 : r ∈ Icc s t := hr
    have h1 := hγ.velocity r hr0
    have h2 := hγ'.velocity r hr0
    have h1t := hγ.velocity t ⟨hst, le_rfl⟩
    have h2t := hγ'.velocity t ⟨hst, le_rfl⟩
    have hintγ_rt : IntervalIntegrable (fun τ => E τ (γ τ).1) volume r t := by
      exact hγ.integrable.mono_set (by
        rw [uIcc_of_le hr0.2, uIcc_of_le hst]
        exact Icc_subset_Icc hr0.1 le_rfl)
    have hintγ'_rt : IntervalIntegrable (fun τ => E τ (γ' τ).1) volume r t := by
      exact hγ'.integrable.mono_set (by
        rw [uIcc_of_le hr0.2, uIcc_of_le hst]
        exact Icc_subset_Icc hr0.1 le_rfl)
    have hint_srγ : IntervalIntegrable (fun τ => E τ (γ τ).1) volume s r := by
      exact hγ.integrable.mono_set (by
        rw [uIcc_of_le hr0.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hr0.2)
    have hint_srγ' : IntervalIntegrable (fun τ => E τ (γ' τ).1) volume s r := by
      exact hγ'.integrable.mono_set (by
        rw [uIcc_of_le hr0.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hr0.2)
    have hsplitγ := intervalIntegral.integral_add_adjacent_intervals hint_srγ hintγ_rt
    have hsplitγ' := intervalIntegral.integral_add_adjacent_intervals hint_srγ' hintγ'_rt
    have hnoise : Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p s) -
        Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p s) = 0 := by abel
    calc (γ r).2 - (γ' r).2
        = ((z₁.2 + (∫ τ in s..r, E τ (γ τ).1) +
              Real.sqrt (2 * ν) • (noiseAt p r - noiseAt p s)) -
            (z₂.2 + (∫ τ in s..r, E τ (γ' τ).1) +
              Real.sqrt (2 * ν) • (noiseAt p r - noiseAt p s))) := by rw [h1, h2]
      _ = ((γ t).2 - (γ' t).2) -
            ((∫ τ in r..t, E τ (γ τ).1) - (∫ τ in r..t, E τ (γ' τ).1)) := by
          have hs1 : (∫ τ in s..t, E τ (γ τ).1) =
              (∫ τ in s..r, E τ (γ τ).1) + ∫ τ in r..t, E τ (γ τ).1 := hsplitγ.symm
          have hs2 : (∫ τ in s..t, E τ (γ' τ).1) =
              (∫ τ in s..r, E τ (γ' τ).1) + ∫ τ in r..t, E τ (γ' τ).1 := hsplitγ'.symm
          rw [h1t, h2t, hs1, hs2]
          have := hnoise
          abel
      _ = ((γ t).2 - (γ' t).2) -
          ∫ τ in r..t, (E τ (γ τ).1 - E τ (γ' τ).1) := by
          rw [intervalIntegral.integral_sub hintγ_rt hintγ'_rt]
  have hXformula : ∀ r ∈ Icc s t,
      (γ r).1 - (γ' r).1 =
        ((γ t).1 - (γ' t).1) - ∫ τ in r..t, ((γ τ).2 - (γ' τ).2) := by
    intro r hr
    have h1 := hγ.position r hr
    have h2 := hγ'.position r hr
    have h1t := hγ.position t ⟨hst, le_rfl⟩
    have h2t := hγ'.position t ⟨hst, le_rfl⟩
    have hintγ_rt : IntervalIntegrable (fun τ => (γ τ).2) volume r t := by
      have hc : ContinuousOn (fun τ : ℝ => (γ τ).2) (Icc r t) :=
        (continuous_snd.comp_continuousOn hcont_γ).mono
          (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hintγ'_rt : IntervalIntegrable (fun τ => (γ' τ).2) volume r t := by
      have hc : ContinuousOn (fun τ : ℝ => (γ' τ).2) (Icc r t) :=
        (continuous_snd.comp_continuousOn hcont_γ').mono
          (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hint_srγ : IntervalIntegrable (fun τ => (γ τ).2) volume s r :=
      ((continuous_snd.comp_continuousOn hcont_γ).mono
        (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
    have hint_srγ' : IntervalIntegrable (fun τ => (γ' τ).2) volume s r :=
      ((continuous_snd.comp_continuousOn hcont_γ').mono
        (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
    have hsplitγ := intervalIntegral.integral_add_adjacent_intervals hint_srγ hintγ_rt
    have hsplitγ' := intervalIntegral.integral_add_adjacent_intervals hint_srγ' hintγ'_rt
    calc (γ r).1 - (γ' r).1
        = ((z₁.1 + ∫ τ in s..r, (γ τ).2) - (z₂.1 + ∫ τ in s..r, (γ' τ).2)) := by
          rw [h1, h2]
      _ = ((γ t).1 - (γ' t).1) -
            ((∫ τ in r..t, (γ τ).2) - (∫ τ in r..t, (γ' τ).2)) := by
          have hs1 : (∫ τ in s..t, (γ τ).2) =
              (∫ τ in s..r, (γ τ).2) + ∫ τ in r..t, (γ τ).2 := hsplitγ.symm
          have hs2 : (∫ τ in s..t, (γ' τ).2) =
              (∫ τ in s..r, (γ' τ).2) + ∫ τ in r..t, (γ' τ).2 := hsplitγ'.symm
          rw [h1t, h2t, hs1, hs2]
          abel
      _ = ((γ t).1 - (γ' t).1) -
          ∫ τ in r..t, ((γ τ).2 - (γ' τ).2) := by
          rw [intervalIntegral.integral_sub hintγ_rt hintγ'_rt]
  -- pointwise backward bounds
  have hg_bound : ∀ r ∈ Icc s t, g r ≤ g t + C₀ * ∫ τ in r..t, f τ := by
    intro r hr
    have hintγ_rt : IntervalIntegrable (fun τ => E τ (γ τ).1) volume r t :=
      hγ.integrable.mono_set (by
        rw [uIcc_of_le hr.2, uIcc_of_le hst]
        exact Icc_subset_Icc hr.1 le_rfl)
    have hintγ'_rt : IntervalIntegrable (fun τ => E τ (γ' τ).1) volume r t :=
      hγ'.integrable.mono_set (by
        rw [uIcc_of_le hr.2, uIcc_of_le hst]
        exact Icc_subset_Icc hr.1 le_rfl)
    have hEint : IntervalIntegrable
        (fun τ => E τ (γ τ).1 - E τ (γ' τ).1) volume r t :=
      hintγ_rt.sub hintγ'_rt
    have hnorm_int : ‖∫ τ in r..t, (E τ (γ τ).1 - E τ (γ' τ).1)‖ ≤
        ∫ τ in r..t, ‖E τ (γ τ).1 - E τ (γ' τ).1‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr.2
    have hf_int : IntervalIntegrable f volume r t := by
      have hc : ContinuousOn f (Icc r t) :=
        hcont_f.mono (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hmono : ∫ τ in r..t, ‖E τ (γ τ).1 - E τ (γ' τ).1‖ ≤
        ∫ τ in r..t, C₀ * f τ := by
      refine intervalIntegral.integral_mono_on hr.2 hEint.norm (hf_int.const_mul C₀) ?_
      intro τ hτ
      have hτT : τ ∈ Icc (0 : ℝ) T :=
        ⟨hs.trans (hr.1.trans hτ.1), hτ.2.trans htT⟩
      exact hE_lip τ hτT (γ τ).1 (γ' τ).1
    have hconst : ∫ τ in r..t, C₀ * f τ = C₀ * ∫ τ in r..t, f τ := by
      rw [intervalIntegral.integral_const_mul]
    calc g r = ‖(γ r).2 - (γ' r).2‖ := rfl
      _ = ‖((γ t).2 - (γ' t).2) -
            ∫ τ in r..t, (E τ (γ τ).1 - E τ (γ' τ).1)‖ := by rw [hVformula r hr]
      _ ≤ ‖(γ t).2 - (γ' t).2‖ +
            ‖∫ τ in r..t, (E τ (γ τ).1 - E τ (γ' τ).1)‖ := norm_sub_le _ _
      _ ≤ g t + ∫ τ in r..t, ‖E τ (γ τ).1 - E τ (γ' τ).1‖ := by
          have : ‖(γ t).2 - (γ' t).2‖ = g t := rfl
          linarith
      _ ≤ g t + ∫ τ in r..t, C₀ * f τ := by linarith
      _ = g t + C₀ * ∫ τ in r..t, f τ := by rw [hconst]
  have hf_bound : ∀ r ∈ Icc s t, f r ≤ f t + ∫ τ in r..t, g τ := by
    intro r hr
    have hintγ_rt : IntervalIntegrable (fun τ => (γ τ).2) volume r t := by
      have hc : ContinuousOn (fun τ : ℝ => (γ τ).2) (Icc r t) :=
        (continuous_snd.comp_continuousOn hcont_γ).mono (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hintγ'_rt : IntervalIntegrable (fun τ => (γ' τ).2) volume r t := by
      have hc : ContinuousOn (fun τ : ℝ => (γ' τ).2) (Icc r t) :=
        (continuous_snd.comp_continuousOn hcont_γ').mono (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hint : IntervalIntegrable (fun τ => (γ τ).2 - (γ' τ).2) volume r t :=
      hintγ_rt.sub hintγ'_rt
    have hg_int : IntervalIntegrable g volume r t := by
      have hc : ContinuousOn g (Icc r t) :=
        hcont_g.mono (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hnorm_int : ‖∫ τ in r..t, ((γ τ).2 - (γ' τ).2)‖ ≤
        ∫ τ in r..t, g τ := by
      have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun τ =>
        (γ τ).2 - (γ' τ).2) hr.2
      simpa [g] using h
    calc f r = ‖(γ r).1 - (γ' r).1‖ := rfl
      _ = ‖((γ t).1 - (γ' t).1) - ∫ τ in r..t, ((γ τ).2 - (γ' τ).2)‖ := by
          rw [hXformula r hr]
      _ ≤ ‖(γ t).1 - (γ' t).1‖ +
            ‖∫ τ in r..t, ((γ τ).2 - (γ' τ).2)‖ := norm_sub_le _ _
      _ ≤ f t + ∫ τ in r..t, g τ := by
          have : ‖(γ t).1 - (γ' t).1‖ = f t := rfl
          linarith
  -- combined backward inequality
  have hh_bound : ∀ r ∈ Icc s t,
      h r ≤ h t + (1 + C₀) * ∫ τ in r..t, h τ := by
    intro r hr
    have hf_int : IntervalIntegrable f volume r t := by
      have hc : ContinuousOn f (Icc r t) :=
        hcont_f.mono (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hg_int : IntervalIntegrable g volume r t := by
      have hc : ContinuousOn g (Icc r t) :=
        hcont_g.mono (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hh_int : IntervalIntegrable h volume r t := by
      have hc : ContinuousOn h (Icc r t) :=
        hcont_h.mono (Icc_subset_Icc hr.1 le_rfl)
      exact hc.intervalIntegrable_of_Icc hr.2
    have hfg : ∫ τ in r..t, f τ ≤ ∫ τ in r..t, h τ := by
      refine intervalIntegral.integral_mono_on hr.2 hf_int hh_int ?_
      intro τ _
      dsimp [h]
      linarith [norm_nonneg ((γ τ).2 - (γ' τ).2)]
    have hgh : ∫ τ in r..t, g τ ≤ ∫ τ in r..t, h τ := by
      refine intervalIntegral.integral_mono_on hr.2 hg_int hh_int ?_
      intro τ _
      dsimp [h]
      linarith [norm_nonneg ((γ τ).1 - (γ' τ).1)]
    have hb1 := hg_bound r hr
    have hb2 := hf_bound r hr
    have hI_nn : 0 ≤ ∫ τ in r..t, h τ :=
      intervalIntegral.integral_nonneg hr.2 (fun _ _ => by
        dsimp [h, f, g]; exact add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsum_int : C₀ * (∫ τ in r..t, f τ) + (∫ τ in r..t, g τ) ≤
        (1 + C₀) * (∫ τ in r..t, h τ) := by
      have h1 : C₀ * (∫ τ in r..t, f τ) ≤ C₀ * (∫ τ in r..t, h τ) :=
        mul_le_mul_of_nonneg_left hfg hC₀
      have h2 : (∫ τ in r..t, g τ) ≤ (∫ τ in r..t, h τ) := hgh
      let A : ℝ := (∫ τ in r..t, h τ)
      have h3 : C₀ * A + A = (1 + C₀) * A := by ring
      calc C₀ * (∫ τ in r..t, f τ) + (∫ τ in r..t, g τ)
          ≤ C₀ * A + A := add_le_add h1 h2
        _ = (1 + C₀) * (∫ τ in r..t, h τ) := h3
    calc h r = f r + g r := rfl
      _ ≤ (f t + (∫ τ in r..t, g τ)) + (g t + C₀ * (∫ τ in r..t, f τ)) := by
          linarith [hb1, hb2]
      _ = h t + (C₀ * (∫ τ in r..t, f τ) + (∫ τ in r..t, g τ)) := by
          have : h t = f t + g t := rfl
          rw [this]; ring
      _ ≤ h t + (1 + C₀) * (∫ τ in r..t, h τ) := by
          nlinarith [hsum_int]
  -- reversed Grönwall on [0, t-s]
  let u : ℝ → ℝ := fun σ => h (t - σ)
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) (t - s)) := by
    exact hcont_h.comp (continuous_const.sub continuous_id).continuousOn
      (fun σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩)
  have hu_nn : ∀ σ ∈ Icc (0 : ℝ) (t - s), 0 ≤ u σ := by
    intro σ hσ
    dsimp [u, h, f, g]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hu_bound : ∀ σ ∈ Icc (0 : ℝ) (t - s),
      u σ ≤ h t + (1 + C₀) * ∫ q in (0 : ℝ)..σ, u q := by
    intro σ hσ
    have hσmem : t - σ ∈ Icc s t := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hb := hh_bound (t - σ) hσmem
    have hchange : ∫ q in (0 : ℝ)..σ, u q = ∫ τ in t - σ..t, h τ := by
      dsimp [u]
      have := intervalIntegral.integral_comp_sub_left (f := h) (a := (0 : ℝ)) (b := σ) t
      simpa [sub_zero, sub_sub_cancel] using this
    dsimp [u]
    rw [hchange]
    exact hb
  have hht_nn : 0 ≤ h t := by
    dsimp [h, f, g]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgron := trkS2_gronwall_integral (u := u) (a := (0 : ℝ)) (b := t - s)
    (c := h t) (L := 1 + C₀) hh hu_cont hu_nn hht_nn (by linarith : 0 ≤ 1 + C₀) hu_bound
  have hzero : t - (t - s) = s := by ring
  have hval := hgron (t - s) ⟨hh, le_rfl⟩
  have hval' : h s ≤ h t * Real.exp ((1 + C₀) * (t - s - 0)) := by
    simpa [u, hzero, sub_zero] using hval
  have hexp_le : Real.exp ((1 + C₀) * (t - s - 0)) ≤ Real.exp ((1 + C₀) * T) := by
    apply Real.exp_le_exp.mpr
    have hle : t - s - 0 ≤ T := by linarith
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  have hhs : h s ≤ h t * Real.exp ((1 + C₀) * T) := by
    have h2 : h t * Real.exp ((1 + C₀) * (t - s - 0)) ≤
        h t * Real.exp ((1 + C₀) * T) :=
      mul_le_mul_of_nonneg_left hexp_le hht_nn
    exact hval'.trans h2
  have hprod : ‖z₁ - z₂‖ ≤ h s := by
    have hz1 : γ s = z₁ := hγ.start
    have hz2 : γ' s = z₂ := hγ'.start
    rw [Prod.norm_def]
    dsimp [h, f, g]
    rw [hz1, hz2]
    change max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ ≤
      ‖z₁.1 - z₂.1‖ + ‖z₁.2 - z₂.2‖
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hht : h t ≤ 2 * ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ := by
    have hnorm : ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ =
        max (‖(γ t).1 - (γ' t).1‖) (‖(γ t).2 - (γ' t).2‖) := by
      rw [Prod.norm_def]
      rfl
    dsimp [h, f, g]
    have hf_le : ‖(γ t).1 - (γ' t).1‖ ≤
        ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ := by
      rw [hnorm]; exact le_max_left _ _
    have hg_le : ‖(γ t).2 - (γ' t).2‖ ≤
        ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ := by
      rw [hnorm]; exact le_max_right _ _
    linarith
  calc ‖z₁ - z₂‖ ≤ h s := hprod
    _ ≤ h t * Real.exp ((1 + C₀) * T) := hhs
    _ ≤ 2 * ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ *
          Real.exp ((1 + C₀) * T) := by
        have hexp_nn : 0 ≤ Real.exp ((1 + C₀) * T) := (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_right hht hexp_nn
        linarith
    _ = 2 * Real.exp ((1 + C₀) * T) *
          ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ := by ring

/-- Antilipschitz form of the backward stability estimate. -/
theorem trkA4_end_antilipschitz {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    AntilipschitzWith (Real.toNNReal (2 * Real.exp ((1 + C₀) * T)))
      (trkA4_end Φ p s t) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  have hK_nn : 0 ≤ 2 * Real.exp ((1 + C₀) * T) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hinj : Function.Injective (trkA4_end Φ p s t) := by
    intro z₁ z₂ hz
    have h := trkA4_backward_diff_le hT hν hE_meas hE_bdd hE_lip hΦ p hs hst htT z₁ z₂
    rw [hz, sub_self, norm_zero] at h
    have hle : ‖z₁ - z₂‖ ≤ 0 := by simpa using h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  refine AntilipschitzWith.of_le_mul_dist (fun z₁ z₂ => ?_)
  rw [Real.coe_toNNReal _ hK_nn]
  have h := trkA4_backward_diff_le hT hν hE_meas hE_bdd hE_lip hΦ p hs hst htT z₁ z₂
  simpa [dist_eq_norm] using h

end VPFPChaos.Tracking.A4

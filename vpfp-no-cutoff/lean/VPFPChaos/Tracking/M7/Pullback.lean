module

public import VPFPChaos.Tracking.M7.FractionLower
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Block L (m7): pulling the position lower bounds back to the sample law

This file transfers the product-measure lower bounds on configurations of positions to
the canonical sample space `Config N × Noise N` through the projection to positions, and
combines them with the time-zero force reduction `trkL_trackSup_ge_initialForce` (with the
`S2` input `hcont` kept explicit).
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- Measurability of the averaged force-error superlevel set in position coordinates. -/
lemma trkM7_positionsEvent_measurable {N : ℕ} {thr : ℝ} {E0 : Pos → Pos}
    (hE0 : Measurable E0) :
    MeasurableSet {c : Fin N → Pos | thr ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖(N : ℝ)⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
        kC (c i - c j)) - E0 (c i)‖} := by
  classical
  have hkmeas : ∀ i j : Fin N,
      Measurable fun c : Fin N → Pos => kC (c i - c j) := by
    intro i j
    exact trkL_kC_measurable.comp
      ((measurable_pi_apply (X := fun _ : Fin N => Pos) i).sub
        (measurable_pi_apply (X := fun _ : Fin N => Pos) j))
  have herr : ∀ i : Fin N, Measurable fun c : Fin N → Pos =>
      ‖(N : ℝ)⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
        kC (c i - c j)) - E0 (c i)‖ := by
    intro i
    have hsum : Measurable fun c : Fin N → Pos =>
        ∑ j ∈ (Finset.univ : Finset (Fin N)).erase i, kC (c i - c j) :=
      Finset.measurable_sum _ fun j _ => hkmeas i j
    have hsm : Measurable fun c : Fin N → Pos =>
        (N : ℝ)⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          kC (c i - c j)) :=
      hsum.const_smul (N : ℝ)⁻¹
    have hEsub : Measurable fun c : Fin N → Pos => E0 (c i) :=
      hE0.comp (measurable_pi_apply (X := fun _ : Fin N => Pos) i)
    have hfun : Measurable fun c : Fin N → Pos =>
        (N : ℝ)⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          kC (c i - c j)) - E0 (c i) := by
      have h := hsm.sub hEsub
      convert h using 1
    exact continuous_norm.measurable.comp hfun
  have hfun : Measurable fun c : Fin N → Pos =>
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖(N : ℝ)⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          kC (c i - c j)) - E0 (c i)‖ :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => herr i)
  exact (isClosed_le continuous_const continuous_id).measurableSet.preimage hfun

/-- **l^p lower bound from the fraction estimate.** Given the fraction estimate and the
time-zero force reduction (with the `S2` continuity input `hcont` explicit), the tracking
`L^p` norm dominates `(D t) D^{1/p}`. -/
theorem trkM7_lpNorm_lower_of_fraction {T C₀ m κ : ℝ} (hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    {n : ℕ} {R r t A₁ A₂ pmax : ℝ}
    (hR : 1 ≤ R)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcube : ENNReal.ofReal (1 / 2) ≤ (trkL_spatialMeasure fIn) (trkL_cube R))
    (hA₁def : A₁ = trkL_spatialConst C₀ κ * (8 * Real.pi * r))
    (hA₂def : A₂ = trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r))
    (hpmax_def : pmax = trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3)
    (hpmax1 : pmax ≤ 1)
    (ht : 0 < t)
    (hnum : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C₀ ≤ r ^ (-2 : ℝ))
    (hgap : 0 < ((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁))
    (hsmall : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C₀ ^ 2)) /
          (((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁)) ^ 2) ≤ 1 / 2)
    (Z : Config (n + 2) × Noise (n + 2) → ℝ → Config (n + 2))
    (hsol : Solves T ν fIn W Z)
    (hcont : ∀ᵐ q ∂(oneLaw fIn W),
      Tendsto (fun s => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1)))
    {p : ℝ} (hp0 : 0 < p) :
    ENNReal.ofReal
        ((((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) * t *
          ((((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) ^ (1 / p)))
      ≤ lpNorm (sampleLaw (n + 2) fIn W) p (trackSup 1 T Z γ) := by
  classical
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  have hWprob : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have : IsProbabilityMeasure (sampleLaw (n + 2) fIn W) := by
    unfold sampleLaw; infer_instance
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμdef
  have hμinst : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  have hE0meas : Measurable (fun x : Pos => E 0 x) := trkM7_E0_measurable hT hdata
  set D : ℝ := ((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3) with hDdef
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  have hDt0 : 0 ≤ D * t := mul_nonneg hD0 ht.le
  -- fraction estimate in position space
  set Epos : Set (Fin (n + 2) → Pos) :=
    {c | D * t ≤ ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 2),
      ‖((n + 2 : ℕ) : ℝ)⁻¹ • (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i,
        kC (c i - c j)) - E 0 (c i)‖} with hEposdef
  have hEpos_meas : MeasurableSet Epos := by
    have h := trkM7_positionsEvent_measurable (N := n + 2) (thr := D * t) hE0meas
    exact h
  have hfrac : ENNReal.ofReal D ≤ (Measure.pi fun _ : Fin (n + 2) => μ) Epos := by
    have h := trkM7_fraction_lower (T := T) (C₀ := C₀) (m := m) (κ := κ) (ν := ν)
      hT hC₀ hm hκ hdata hR hr0 hr1 hcube hA₁def hA₂def hpmax_def hpmax1 ht
      hnum hgap hsmall
    simpa [D, hDdef, Epos, hEposdef, μ] using h
  set P : Measure (Config (n + 2) × Noise (n + 2)) := sampleLaw (n + 2) fIn W with hPdef
  set Ew : Set (Config (n + 2) × Noise (n + 2)) := trkM7_posOf ⁻¹' Epos with hEwdef
  have hEw_meas : MeasurableSet Ew :=
    (trkM7_positions_measurable (N := n + 2)) hEpos_meas
  have hPE : P Ew = (Measure.pi fun _ : Fin (n + 2) => μ) Epos := by
    have h := trkM7_measure_sampleLaw_positions (N := n + 2) (fIn := fIn) (W := W)
      Epos hEpos_meas
    simpa [P, hPdef, Ew, hEwdef, μ, hμdef] using h
  have hPE_lower : ENNReal.ofReal D ≤ P Ew := by
    rw [hPE]; exact hfrac
  -- time-zero force reduction
  have hinit := trkL_trackSup_ge_initialForce (N := n + 2) (by omega) hT hdata Z hsol hcont
  -- pointwise comparison
  set g : Config (n + 2) × Noise (n + 2) → ℝ≥0∞ :=
    Ew.indicator (fun _ => ENNReal.ofReal (D * t)) with hgdef
  have hg_le : ∀ᵐ ω ∂P, g ω ≤ trackSup 1 T Z γ ω := by
    filter_upwards [hinit] with ω hωinit
    by_cases hmem : ω ∈ Ew
    · have hmem' : trkM7_posOf ω ∈ Epos := hmem
      have hreal : D * t ≤ ((n + 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 2), ‖forceC (n + 2) ω.1 i - E 0 (ω.1 i).1‖ := by
        simpa [Epos, hEposdef, forceC, trkM7_posOf] using hmem'
      have hgm : g ω = ENNReal.ofReal (D * t) := by
        simp [g, hgdef, Set.indicator, hmem]
      rw [hgm]
      calc ENNReal.ofReal (D * t)
          ≤ ENNReal.ofReal (((n + 2 : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin (n + 2), ‖forceC (n + 2) ω.1 i - E 0 (ω.1 i).1‖) :=
            ENNReal.ofReal_le_ofReal hreal
        _ ≤ trackSup 1 T Z γ ω := hωinit
    · simp [g, hgdef, Set.indicator, hmem]
  have hpow_le : ∀ᵐ ω ∂P, g ω ^ p ≤ trackSup 1 T Z γ ω ^ p := by
    filter_upwards [hg_le] with ω hω
    exact ENNReal.rpow_le_rpow hω hp0.le
  have hgpow_int : ∫⁻ ω, g ω ^ p ∂P = (ENNReal.ofReal (D * t)) ^ p * P Ew := by
    have hgp : (fun ω => g ω ^ p) =
        Ew.indicator (fun _ => (ENNReal.ofReal (D * t)) ^ p) := by
      funext ω
      by_cases h : ω ∈ Ew
      · simp [g, hgdef, Set.indicator, h]
      · simp [g, hgdef, Set.indicator, h, ENNReal.zero_rpow_of_pos hp0]
    rw [hgp, lintegral_indicator hEw_meas, setLIntegral_const]
  have hpow_ofReal : (ENNReal.ofReal (D * t)) ^ p = ENNReal.ofReal ((D * t) ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg hDt0 hp0.le
  have hlow : ENNReal.ofReal ((D * t) ^ p * D) ≤
      ∫⁻ ω, trackSup 1 T Z γ ω ^ p ∂P := by
    have h1 : (ENNReal.ofReal (D * t)) ^ p * ENNReal.ofReal D ≤
        (ENNReal.ofReal (D * t)) ^ p * P Ew := by
      gcongr
    have h2 : (ENNReal.ofReal (D * t)) ^ p * P Ew =
        ∫⁻ ω, g ω ^ p ∂P := hgpow_int.symm
    have h3 : ∫⁻ ω, g ω ^ p ∂P ≤ ∫⁻ ω, trackSup 1 T Z γ ω ^ p ∂P :=
      lintegral_mono_ae hpow_le
    have h4 : (ENNReal.ofReal (D * t)) ^ p * ENNReal.ofReal D =
        ENNReal.ofReal ((D * t) ^ p * D) := by
      rw [hpow_ofReal, ← ENNReal.ofReal_mul (Real.rpow_nonneg hDt0 p)]
    rw [← h4]
    have h12 : (ENNReal.ofReal (D * t)) ^ p * ENNReal.ofReal D ≤
        ∫⁻ ω, g ω ^ p ∂P := by
      rw [h2] at h1
      exact h1
    exact h12.trans h3
  -- take the `1/p` power
  have hraw : ((((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) * t *
      ((((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3)) ^ (1 / p)))
      = (D * t) * D ^ (1 / p) := by
    rw [hDdef]
  rw [hraw]
  unfold lpNorm
  have hnon : 0 ≤ (D * t) ^ p * D := mul_nonneg (Real.rpow_nonneg hDt0 p) hD0
  have hpdiv : 0 < 1 / p := by positivity
  have hreal_eq : (D * t) * D ^ (1 / p) = ((D * t) ^ p * D) ^ (1 / p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hDt0 p) hD0]
    congr 1
    rw [← Real.rpow_mul hDt0 p (1 / p)]
    rw [mul_one_div_cancel hp0.ne', Real.rpow_one]
  calc ENNReal.ofReal ((D * t) * D ^ (1 / p))
      = ENNReal.ofReal (((D * t) ^ p * D) ^ (1 / p)) := by rw [hreal_eq]
    _ = (ENNReal.ofReal ((D * t) ^ p * D)) ^ (1 / p) :=
        (ENNReal.ofReal_rpow_of_nonneg hnon hpdiv.le).symm
    _ ≤ (∫⁻ ω, trackSup 1 T Z γ ω ^ p ∂P) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlow hpdiv.le

/-- **Tail event lower bound from the tag-0 estimate.** The tag-0 event gives a measurable
event on which `trackSup` is at least `t / N`, with probability at least
`(n+1)/2 · (1/(500 R³)) r³`. -/
theorem trkM7_tail_event_of_tag0 {T C₀ m κ : ℝ} (hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    {n : ℕ} {R r t A₁ A₂ pmax : ℝ}
    (hR : 1 ≤ R)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcube : ENNReal.ofReal (1 / 2) ≤ (trkL_spatialMeasure fIn) (trkL_cube R))
    (hA₁def : A₁ = trkL_spatialConst C₀ κ * (8 * Real.pi * r))
    (hA₂def : A₂ = trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r))
    (hpmax_def : pmax = trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3)
    (hpmax1 : pmax ≤ 1)
    (ht : 0 < t)
    (hnum : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C₀ ≤ r ^ (-2 : ℝ))
    (hgap : 0 < ((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁))
    (hsmall : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C₀ ^ 2)) /
          (((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁)) ^ 2) ≤ 1 / 2)
    (Z : Config (n + 2) × Noise (n + 2) → ℝ → Config (n + 2))
    (hsol : Solves T ν fIn W Z)
    (hcont : ∀ᵐ q ∂(oneLaw fIn W),
      Tendsto (fun s => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1))) :
    ∃ Ev : Set (Config (n + 2) × Noise (n + 2)),
      MeasurableSet Ev ∧
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2 * ((1 / (500 * R ^ 3)) * r ^ 3))
        ≤ sampleLaw (n + 2) fIn W Ev ∧
      ∀ᵐ ω ∂(sampleLaw (n + 2) fIn W), ω ∈ Ev →
        ENNReal.ofReal (t / ((n + 2 : ℕ) : ℝ)) ≤ trackSup 1 T Z γ ω := by
  classical
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  have hWprob : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have : IsProbabilityMeasure (sampleLaw (n + 2) fIn W) := by
    unfold sampleLaw; infer_instance
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμdef
  have hμinst : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  have hE0meas : Measurable (fun x : Pos => E 0 x) := trkM7_E0_measurable hT hdata
  set E0 : Pos → Pos := fun x => E 0 x with hE0def
  -- the tag-0 set is measurable
  have htag_meas : MeasurableSet (trkM7_tag0Set (n := n) R r t E0) := by
    rw [← trkM7_tagSet_zero_eq (n := n) R r t E0]
    exact trkM7_tagSet_measurable hE0meas 0
  have htag_lower : ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2 *
      ((1 / (500 * R ^ 3)) * r ^ 3)) ≤
      (Measure.pi fun _ : Fin (n + 2) => μ) (trkM7_tag0Set (n := n) R r t E0) := by
    have h := trkM7_tag0Set_lower (T := T) (C₀ := C₀) (m := m) (κ := κ) (ν := ν)
      hT hC₀ hm hκ hdata hR hr0 hr1 hcube hA₁def hA₂def hpmax_def hpmax1 ht
      hnum hgap hsmall
    simpa [E0, μ] using h
  set P : Measure (Config (n + 2) × Noise (n + 2)) := sampleLaw (n + 2) fIn W with hPdef
  set Ev : Set (Config (n + 2) × Noise (n + 2)) :=
    trkM7_posOf ⁻¹' trkM7_tag0Set (n := n) R r t E0 with hEvdef
  have hEv_meas : MeasurableSet Ev := (trkM7_positions_measurable (N := n + 2)) htag_meas
  have hPE : P Ev = (Measure.pi fun _ : Fin (n + 2) => μ) (trkM7_tag0Set (n := n) R r t E0) := by
    have h := trkM7_measure_sampleLaw_positions (N := n + 2) (fIn := fIn) (W := W)
      (trkM7_tag0Set (n := n) R r t E0) htag_meas
    simpa [P, hPdef, Ev, hEvdef, μ, hμdef] using h
  have hinit := trkL_trackSup_ge_initialForce (N := n + 2) (by omega) hT hdata Z hsol hcont
  refine ⟨Ev, hEv_meas, ?_, ?_⟩
  · rw [hPE]; exact htag_lower
  · filter_upwards [hinit] with ω hωinit hmem
    have hmem' : trkM7_posOf ω ∈ trkM7_tag0Set (n := n) R r t E0 := hmem
    have herr0 : t ≤ ‖forceC (n + 2) ω.1 0 - E 0 (ω.1 0).1‖ := by
      have hsum := trkM7_sum_erase_zero_eq_succ
        (fun j : Fin (n + 2) => kC ((trkM7_posOf ω) 0 - (trkM7_posOf ω) j))
        (by simp [kC])
      have h1 := hmem'.2.2
      rw [← hsum] at h1
      simpa [forceC, trkM7_posOf, E0] using h1
    have hsingle : ‖forceC (n + 2) ω.1 0 - E 0 (ω.1 0).1‖ ≤
        ∑ i : Fin (n + 2), ‖forceC (n + 2) ω.1 i - E 0 (ω.1 i).1‖ := by
      refine Finset.single_le_sum (s := (Finset.univ : Finset (Fin (n + 2))))
        (f := fun i : Fin (n + 2) => ‖forceC (n + 2) ω.1 i - E 0 (ω.1 i).1‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ (0 : Fin (n + 2)))
    have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have havg : t / ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 2), ‖forceC (n + 2) ω.1 i - E 0 (ω.1 i).1‖ := by
      have hmul := mul_le_mul_of_nonneg_left (herr0.trans hsingle)
        (by positivity : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ)⁻¹)
      calc t / ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ)⁻¹ * t := by ring
        _ ≤ ((n + 2 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 2), ‖forceC (n + 2) ω.1 i - E 0 (ω.1 i).1‖ := hmul
    calc ENNReal.ofReal (t / ((n + 2 : ℕ) : ℝ))
        ≤ ENNReal.ofReal (((n + 2 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 2), ‖forceC (n + 2) ω.1 i - E 0 (ω.1 i).1‖) :=
          ENNReal.ofReal_le_ofReal havg
      _ ≤ trackSup 1 T Z γ ω := hωinit

end VPFPChaos.Tracking.M7

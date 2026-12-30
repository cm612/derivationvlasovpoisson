module

public import RieszChaos.ProofsB.SoftReverse.Sdsb3Family
public import RieszChaos.ProofsB.SoftReverse.SdscBarrier
public import RieszChaos.ProofsB.SoftReverse.SdscFinal
public import RieszChaos.ProofsB.SoftReverse.SdscSupB

/-! # Item (7), step B4: the path does not reach the level `γ log N` (prefix `sdsb_`)

Off the event of `sdsb_dev` with `η = γ log N / 4` and off the sup event of `sdsc_supB` (level `γ/4 log N`),
the deterministic barrier `sdsc_barrier` keeps `Λ` below `γ log N` on `[0,T]`.
Here `T₁` depends on `σ`, `C₁` and the constant `C` of the data (through the mean constant `Cm`);
the caller instantiates `C` with `sdy_of_setup`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdsb_pkA_neg {N : ℕ} (P : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun z w => -P z w) Z = -pairKernelAverage P Z := by
  have h : ∀ i j : Fin N, (if i < j then -P (Z i) (Z j) else 0)
      = -(if i < j then P (Z i) (Z j) else 0) := by
    intro i j
    split_ifs <;> simp
  unfold pairKernelAverage
  simp only [h, Finset.sum_neg_distrib, mul_neg]

lemma sdsb_N2d3 {σ : ℝ} (hσ : σ < 2 / 3) (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ (N : ℝ) ^ 2 * softCutoffScale σ N ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : softCutoffScale σ N ^ 3 = (N : ℝ) ^ (-σ * 3) := by
    unfold softCutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have h2 : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
  rw [h3, h2, ← Real.rpow_add hNpos]
  apply Real.one_le_rpow hn1
  linarith

lemma sdsb_logd (σ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    Real.log (1 / softCutoffScale σ N) = σ * Real.log N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold softCutoffScale
  rw [one_div, Real.rpow_neg hNpos.le, inv_inv, Real.log_rpow hNpos]

lemma sdsb_scale_nonneg (σ : ℝ) (N : ℕ) : 0 ≤ softCutoffScale σ N := by
  unfold softCutoffScale
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

lemma sdsb_Y_nonneg {σ K γ : ℝ} (hσ0 : 0 < σ) (hK : 0 ≤ K) (hγ : 0 ≤ γ) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ (N : ℝ) ^ γ * (K * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4 *
      ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
        + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ 1 + Real.log (1 / softCutoffScale σ N) := by
    rw [sdsb_logd σ N hN]
    have := mul_nonneg hσ0.le (Real.log_nonneg hn1)
    linarith
  have hd := sdsb_scale_nonneg σ N
  have hsum : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
      + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ) :=
    add_nonneg (add_nonneg
      (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hd _))
      (mul_nonneg (inv_nonneg.2 hNpos.le) (Real.rpow_nonneg hd _)))
      (Real.rpow_nonneg hNpos.le _)
  exact mul_nonneg (Real.rpow_nonneg hNpos.le _)
    (mul_nonneg (mul_nonneg hK (pow_nonneg hl 4)) hsum)

lemma sdsb_ofReal_of_toReal_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} {b : ℝ} (h : (μ s).toReal ≤ b) : μ s ≤ ENNReal.ofReal b :=
  (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm.le.trans (ENNReal.ofReal_le_ofReal h)

lemma sdsb_sup_tendsto (σ γ C' : ℝ) (hσ0 : 0 < σ) (hγ : 0 < γ) (hC' : 0 ≤ C') :
    Tendsto (fun N : ℕ => C' * (1 + Real.log (1 / softCutoffScale σ N)) ^ 2 / (γ / 4 * Real.log N) ^ 4)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.log N ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hu)
  have hlim := hinv.const_mul (C' * (1 + σ) ^ 2 / (γ / 4) ^ 4)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun N => by
      apply div_nonneg (mul_nonneg hC' (sq_nonneg _))
      positivity
  · filter_upwards [eventually_ge_atTop 2, hu.eventually_ge_atTop 1] with N hN2 hu1
    have hN1 : 1 ≤ N := by omega
    rw [sdsb_logd σ N hN1]
    set u : ℝ := Real.log N with hu_def
    have hu0 : 0 < u := by linarith
    have hnum : (1 + σ * u) ^ 2 ≤ ((1 + σ) * u) ^ 2 := by
      apply pow_le_pow_left₀ (by nlinarith) _ 2
      nlinarith
    calc C' * (1 + σ * u) ^ 2 / (γ / 4 * u) ^ 4
        ≤ C' * ((1 + σ) * u) ^ 2 / (γ / 4 * u) ^ 4 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnum hC'
      _ = C' * (1 + σ) ^ 2 / (γ / 4) ^ 4 * (u ^ 2)⁻¹ := by
          field_simp

/-- **Item (7), step B4.** For a short horizon, the path stays below `γ log N` with probability tending to `0`. -/
theorem sdsb_nostop (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ < 1 / 3) (χ : ℝ → ℝ) (C C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hSup : ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T,
        ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
          ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2)) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ →
      ∀ (fd : ℕ → ℝ → Phase → ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase)
        (S : (N : ℕ) → ℝ → Config N → Config N)
        (O : ∀ N : ℕ, SdyOps C₁ (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))),
        (∀ N, 2 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N)) →
        (∀ N, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
        (∀ N, 2 ≤ N → ∀ s ∈ softTimeInterval T,
          MeasurableSet {Z : Config N | pathLogRatio (S N) (fd N) (fd N 0) s Z
            ≤ min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N}) →
        (∀ N, 2 ≤ N → ∀ s ∈ softTimeInterval T,
          Measurable (sdsb_k χ (softCutoffScale σ N) (fd N) (Φ N) (O N).P T s (N := N))) →
        (∀ N, 2 ≤ N → Measurable (fun p : ℝ × Config N => (softTimeInterval T).indicator
          (fun s => sdsb_G χ (softCutoffScale σ N) (fd N) (Φ N) (O N).P (S N) T
            (min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N) s p.2) p.1)) →
        (∀ N, ∀ Z : Config N, ContinuousOn (fun t => pathLogRatio (S N) (fd N) (fd N 0) t Z)
          (softTimeInterval T)) →
        Tendsto (fun N : ℕ => initialProductLaw (fd N 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T,
            min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z})
          atTop (𝓝 0) := by
  have hγpos : 0 < min ((1 - 3 * σ) / 4) (1 / 80) := lt_min (by linarith) (by norm_num)
  set γ : ℝ := min ((1 - 3 * σ) / 4) (1 / 80) with hγdef
  obtain ⟨T₁m, hT₁m, hmeanC⟩ := sdsc_mean_final C₁ hC₁
  obtain ⟨Cm, hmean⟩ := hmeanC C
  obtain ⟨Cs, hCs0, hsup⟩ := sdsc_supB C C₁ hC₁
  obtain ⟨K, hK0, hK⟩ := sdsb_dev C C₁ hC₁ hSup
  set c : ℝ := |Cm| with hcdef
  have hc0 : 0 ≤ c := abs_nonneg Cm
  have hD16 : 0 < 16 * σ * (c + 1) :=
    mul_pos (by linarith) (by linarith)
  set T₁ : ℝ := min T₁m (γ / (16 * σ * (c + 1))) with hT₁def
  have hT₁pos : 0 < T₁ := lt_min hT₁m (div_pos hγpos hD16)
  have hT₁le : T₁ * (16 * σ * (c + 1)) ≤ γ :=
    (le_div_iff₀ hD16).mp (min_le_right _ _)
  refine ⟨T₁, hT₁pos, ?_⟩
  intro T hT hTT₁ fd Φ S O hD hFlow hmeasE hmeasK hmeasG hcont
  have hTT₁m : T ≤ T₁m := le_trans hTT₁ (min_le_left _ _)
  -- the mean bound on the good part of the horizon
  have hmeanN : ∀ N : ℕ, 2 ≤ N → 8 * (c * T₁) ≤ γ * Real.log N →
      ∀ t ∈ softTimeInterval T, RieszChaos.m (A_t_R (O N).U t) ≤ γ / 4 * Real.log N := by
    intro N hN2 hNc t ht
    have hN1 : 1 ≤ N := by omega
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hLg : 0 ≤ Real.log N := Real.log_nonneg hn1
    have ht0 : 0 ≤ t := ht.1
    have htT : t ≤ T := ht.2
    have htT₁ : t ≤ T₁ := le_trans htT hTT₁
    have htT₁m : t ≤ T₁m := le_trans htT hTT₁m
    obtain ⟨hm0, hmb⟩ := hmean (softCutoffScale σ N) T χ (fd N) (Φ N) (hD N hN2) (O N) t ht htT₁m
    rw [sdsb_logd σ N hN1] at hmb
    have hpos : 0 ≤ 1 + σ * Real.log N := by
      have := mul_nonneg hσ0.le hLg
      linarith
    have h1 : Cm * t * (1 + σ * Real.log N) ≤ c * t * (1 + σ * Real.log N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cm) ht0) hpos
    have h2 : c * t ≤ c * T₁ := mul_le_mul_of_nonneg_left htT₁ hc0
    have h3 : c * t ≤ γ / 8 * Real.log N := by linarith
    have hσt : c * t * σ ≤ γ / 16 := by
      have hA : c * t * σ ≤ c * T₁ * σ :=
        mul_le_mul_of_nonneg_right h2 hσ0.le
      have hB : 0 < T₁ * σ := mul_pos hT₁pos hσ0
      nlinarith
    have h4 : c * t * σ * Real.log N ≤ γ / 16 * Real.log N :=
      mul_le_mul_of_nonneg_right hσt hLg
    have e : c * t * (1 + σ * Real.log N) = c * t + c * t * σ * Real.log N := by ring
    linarith
  -- eventual conditions in `N`
  have hγlog : Tendsto (fun N : ℕ => γ * Real.log N) atTop atTop :=
    Tendsto.const_mul_atTop hγpos (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 8 * (c * T₁) ≤ γ * Real.log N ∧ 4 ≤ γ * Real.log N := by
    filter_upwards [eventually_ge_atTop 2, hγlog.eventually_ge_atTop (max (8 * (c * T₁)) 4)]
      with N h2 hN
    exact ⟨h2, le_trans (le_max_left _ _) hN, le_trans (le_max_right _ _) hN⟩
  -- the per-`N` bound
  have hmainN : ∀ N : ℕ, 2 ≤ N → 8 * (c * T₁) ≤ γ * Real.log N → 4 ≤ γ * Real.log N →
      initialProductLaw (fd N 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T, γ * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z}
        ≤ ENNReal.ofReal (T₁ * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
                + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))))) +
          ENNReal.ofReal (Cs * (1 + Real.log (1 / softCutoffScale σ N)) ^ 2 / (γ / 4 * Real.log N) ^ 4) := by
    intro N hN2 hNc hN4
    have hN1 : 1 ≤ N := by omega
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hLg : 0 ≤ Real.log N := Real.log_nonneg hn1
    haveI : IsProbabilityMeasure (initialProductLaw (fd N 0) N) :=
      isProbabilityMeasure_initialProductLaw ((hD N hN2).prob 0 ⟨le_refl 0, hT.le⟩)
    have hη1 : 1 ≤ γ * Real.log N / 4 := by linarith
    -- B2 bound at level `γ log N` and deviation `η = γ log N / 4`
    have hB2 := hK (softCutoffScale σ N) T χ (fd N) (Φ N) (hD N hN2) (O N) N (S N) γ
      (γ * Real.log N / 4) (hFlow N) hN2 (by linarith) (hmeasE N hN2) (hmeasK N hN2) (hmeasG N hN2)
    have hY := sdsb_Y_nonneg hσ0 hK0 hγpos.le N hN1
    have hinv : (γ * Real.log N / 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hη1
    have hTY : 0 ≤ T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
                + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))) :=
      mul_nonneg hT.le hY
    have hBle : (γ * Real.log N / 4)⁻¹ * (T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
                + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))))) ≤
        T₁ * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
                + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))) :=
      le_trans (mul_le_of_le_one_left hTY hinv) (mul_le_mul_of_nonneg_right hTT₁ hY)
    -- the sup bound
    have hsupN := hsup (softCutoffScale σ N) T χ (fd N) (Φ N) (hD N hN2) (O N) N hN2
      (sdsb_N2d3 (by linarith) N hN1) (γ / 4) (div_pos hγpos (by norm_num))
    -- the set inclusion
    have hsub : {Z : Config N | ∃ t ∈ softTimeInterval T,
          γ * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z} ⊆
        {Z : Config N | ∃ t ∈ softTimeInterval T,
          (∀ u ∈ Icc 0 t, pathLogRatio (S N) (fd N) (fd N 0) u Z ≤ γ * Real.log N) ∧
          γ * Real.log N / 4 < |pathLogRatio (S N) (fd N) (fd N 0) t Z
              - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z - RieszChaos.m (A_t_R (O N).U t)|}
        ∪ {Z : Config N | ∃ t ∈ softTimeInterval T,
          γ / 4 * Real.log N < |pairKernelAverage ((O N).P 0 t) Z|} := by
      intro Z hZ
      obtain ⟨t0, ht0, hLt0⟩ := hZ
      by_contra hnot
      have hE2 : ∀ t ∈ softTimeInterval T,
          |pairKernelAverage ((O N).P 0 t) Z| ≤ γ / 4 * Real.log N := by
        intro t ht
        by_contra hc
        exact hnot (Or.inr ⟨t, ht, not_le.mp hc⟩)
      have hE1 : ∀ t ∈ softTimeInterval T,
          (∀ u ∈ Icc 0 t, pathLogRatio (S N) (fd N) (fd N 0) u Z ≤ γ * Real.log N) →
          |pathLogRatio (S N) (fd N) (fd N 0) t Z
              - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z - RieszChaos.m (A_t_R (O N).U t)|
            ≤ γ * Real.log N / 4 := by
        intro t ht hu
        by_contra hc
        exact hnot (Or.inl ⟨t, ht, hu, not_le.mp hc⟩)
      have hbar := sdsc_barrier
        (Λ := fun t => pathLogRatio (S N) (fd N) (fd N 0) t Z)
        (b := fun t => pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
          + RieszChaos.m (A_t_R (O N).U t))
        (L := γ * Real.log N) (T := T)
        (by nlinarith)
        (hcont N Z)
        (by
          show pathLogRatio (S N) (fd N) (fd N 0) 0 Z = 0
          simp [pathLogRatio, (hFlow N).zero])
        (by
          intro t ht
          show pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
            + RieszChaos.m (A_t_R (O N).U t) ≤ γ * Real.log N / 2
          have h1 := hE2 t ht
          have hneg : pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
              ≤ γ / 4 * Real.log N := by
            rw [sdsb_pkA_neg ((O N).P 0 t)]
            linarith [neg_le_abs (pairKernelAverage ((O N).P 0 t) Z)]
          have hm := hmeanN N hN2 hNc t ht
          linarith)
        (by
          intro t ht hu
          show |pathLogRatio (S N) (fd N) (fd N 0) t Z
              - (pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
                + RieszChaos.m (A_t_R (O N).U t))| ≤ γ * Real.log N / 4
          rw [← sub_sub]
          exact hE1 t ht hu)
      exact absurd (hbar t0 ht0) (not_lt.mpr hLt0)
    calc initialProductLaw (fd N 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T, γ * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z}
        ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add (le_trans hB2 (ENNReal.ofReal_le_ofReal hBle))
          (sdsb_ofReal_of_toReal_le hsupN)
  -- squeeze
  have hF := sdsb_family_tendsto σ hσ0 hσ T₁ K 1 hT₁pos.le hK0 one_pos
  simp only [inv_one, one_mul] at hF
  have hS := sdsb_sup_tendsto σ γ Cs hσ0 hγpos hCs0
  have hlimE := (ENNReal.tendsto_ofReal hF).add (ENNReal.tendsto_ofReal hS)
  rw [ENNReal.ofReal_zero, add_zero] at hlimE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimE
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with N hN
  exact hmainN N hN.1 hN.2.1 hN.2.2

end RieszChaos.ProofsB

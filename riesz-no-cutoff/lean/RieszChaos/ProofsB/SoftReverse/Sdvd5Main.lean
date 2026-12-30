module

public import RieszChaos.ProofsB.SoftReverse.Sdvd4Dev

/-! # V1 `sdvd_dev`: `SdvDevStmt` from `SdvSupStmt` and `SdvMeasStmt` (prefix `sdvd_`, writer B)

Chain: pathwise bound on the good event (`sdvd_pathwise`), indicator of the path event, Tonelli in
`(s, Z₀)` (joint measurability, `SdvMeasStmt`), change of measure at time `t₀ - s` (`sdsa_change`),
change of variables by the flip (`sdv4_productLaw_map`), the per-time bound (`sdvd_perS`),
and the decay of the family rate (`sdsb_family_tendsto`). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- **V1 `sdvb_dev`.** The reversed remainder bound from `hSup` and the measurability input. -/
theorem sdvd_dev (hSup : SdvSupStmt) (hMeas : SdvMeasStmt) : SdvDevStmt := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  refine ⟨1, one_pos, ?_⟩
  intro T hTpos _ hTT0 f fd h S C Φ hF C₂
  obtain ⟨C', hC'0, hC'⟩ := hSup C C₂
  have hK0 : 0 ≤ C' + 2 + C ^ 4 := by positivity
  refine ⟨fun N : ℕ => (2 * T) * ((N : ℝ) ^ (min ((1 - 3 * σ) / 4) (1 / 80)) *
      ((C' + 2 + C ^ 4) * (1 + softLogScale σ N) ^ 4 * ((N : ℝ) ^ (-1 / 2 : ℝ)
        * softCutoffScale σ N ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ)
        + (N : ℝ) ^ (-1 / 2 : ℝ)))), ?_, ?_⟩
  · have := sdsb_family_tendsto σ hσ0 hσ (2 * T) (C' + 2 + C ^ 4) 1 (by linarith) hK0 one_pos
    simpa only [inv_one, one_mul] using this
  · intro N hN2 t₀ ht₀ Ot
    dsimp only
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hD : SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N) := hF.2 N hN1
    have hSN : IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N) := hF.1 N
    have hD' : SdyData C (softCutoffScale σ N) t₀ χ (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) :=
      sdy_reverse hD ht₀.1 ht₀.2
    obtain ⟨hK, hH, hX, hSc⟩ := hMeas C (softCutoffScale σ N) T t₀ χ (fd N) (Φ N) C₂ N hD (S N)
      hSN Ot (sdvdGamma σ * Real.log N) ht₀
    refine ⟨sdvd_rem_meas ht₀.1.le (S N) Ot hX hSc, ?_⟩
    rw [← h.same_initial N]
    have h0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hTpos.le⟩
    have hplr : ∀ u ∈ softTimeInterval T,
        Measurable (fun Z : Config N => pathLogRatio (S N) (fd N) (fd N 0) u Z) := fun u hu =>
      sdvd_plr_meas hSN (fd N) u (hD.regularity.slice_contDiff 0 h0T).continuous.measurable
        (hD.regularity.slice_contDiff u hu).continuous.measurable
    haveI : IsFiniteMeasure (initialProductLaw (fd N 0) N) := by
      haveI : IsProbabilityMeasure (oneParticleMeasure (fd N 0)) := hD.prob 0 h0T
      unfold initialProductLaw productMeasure
      infer_instance
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = sdvdGamma σ * Real.log N := ⟨_, rfl⟩
    rw [← hL] at hH ⊢
    obtain ⟨G, hG⟩ : ∃ G : Set (Config N), G = sdvdGood (S N) (fd N) (fd N 0) T L := ⟨_, rfl⟩
    rw [← hG]
    obtain ⟨Hn, hHn⟩ : ∃ Hn : ℝ × Config N → ℝ≥0∞, Hn = fun p =>
        (softTimeInterval t₀).indicator (fun s => if
          pathLogRatio (S N) (fd N) (fd N 0) (t₀ - s) p.2 ≤ L then
            sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s
              (sdvdF (S N (t₀ - s) p.2)) else 0) p.1 := ⟨_, rfl⟩
    have hHs : ∀ s ∈ Ioc (0 : ℝ) t₀, ∀ Z₀ : Config N, Hn (s, Z₀) = if
        pathLogRatio (S N) (fd N) (fd N 0) (t₀ - s) Z₀ ≤ L then
          sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s
            (sdvdF (S N (t₀ - s) Z₀)) else 0 := by
      intro s hs Z₀
      rw [hHn]
      exact Set.indicator_of_mem (show s ∈ softTimeInterval t₀ from Ioc_subset_Icc_self hs) _
    have hHm : Measurable Hn := by rw [hHn]; exact hH
    have hHon : ∀ s ∈ Ioc (0 : ℝ) t₀, ∀ Z₀ ∈ G, Hn (s, Z₀)
        = sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s
          (sdvdF (S N (t₀ - s) Z₀)) := by
      intro s hs Z₀ hZ
      have hu : t₀ - s ∈ softTimeInterval T := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
      have hle : pathLogRatio (S N) (fd N) (fd N 0) (t₀ - s) Z₀ ≤ L := by
        rw [hG] at hZ
        unfold sdvdGood at hZ
        exact hZ (t₀ - s) hu
      rw [hHs s hs Z₀]
      simp only [if_pos hle]
    have hstep1 : ∀ Z₀ ∈ G, ENNReal.ofReal |sdvdRem (S N) Ot (S N t₀ Z₀)|
        ≤ 2 * ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, Hn (s, Z₀) := by
      intro Z₀ hZ
      have e : ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, Hn (s, Z₀) = ∫⁻ s : ℝ in Ioc (0:ℝ) t₀,
          sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s
            (sdvdF (S N (t₀ - s) Z₀)) :=
        setLIntegral_congr_fun measurableSet_Ioc (fun s hs => hHon s hs Z₀ hZ)
      rw [e]
      exact sdvd_pathwise ht₀.1 (S N) hSN Ot Z₀
    have hΦ2m : Measurable (fun Z₀ : Config N => ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, Hn (s, Z₀)) :=
      (hHm.comp (measurable_snd.prodMk measurable_fst) : Measurable (fun p : Config N × ℝ => Hn (p.2, p.1))).lintegral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) t₀))
    have hswap : ∫⁻ Z₀, (∫⁻ s : ℝ in Ioc (0:ℝ) t₀, Hn (s, Z₀)) ∂(initialProductLaw (fd N 0) N)
        = ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, ∫⁻ Z₀, Hn (s, Z₀) ∂(initialProductLaw (fd N 0) N) :=
      (lintegral_lintegral_swap (μ := volume.restrict (Ioc (0:ℝ) t₀))
        (ν := initialProductLaw (fd N 0) N) (f := fun s Z₀ => Hn (s, Z₀))
        hHm.aemeasurable).symm
    -- per-time bound
    have hpers : ∀ s ∈ Ioc (0 : ℝ) t₀, ∫⁻ Z₀, Hn (s, Z₀) ∂(initialProductLaw (fd N 0) N)
        ≤ ENNReal.ofReal (Real.exp L * ((C' + 2 + C ^ 4) * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
          * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
            + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))) := by
      intro s hs
      have hs0 : s ∈ softTimeInterval t₀ := ⟨hs.1.le, hs.2⟩
      have hu : t₀ - s ∈ softTimeInterval T := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
      have hset : MeasurableSet {Z₀ : Config N | pathLogRatio (S N) (fd N) (fd N 0) (t₀ - s) Z₀ ≤ L} :=
        measurableSet_le (hplr (t₀ - s) hu) measurable_const
      have hFy0 : Measurable (fun y : Config N => sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N))
          (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s y) := by
        unfold sdsb_F'
        exact ((hK s hs0).comp (sdsb_pi_meas (N := N) hD' hs0)).add
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (sdsb_sdsa_meas hD' hs0)))
      have hFm : Measurable (fun Y : Config N => sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N))
          (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s (sdvdF Y)) := hFy0.comp sdv4_F_measurable
      have hpt : ∫⁻ Z₀, Hn (s, Z₀) ∂(initialProductLaw (fd N 0) N)
          = ∫⁻ Z₀ in {Z₀ : Config N | pathLogRatio (S N) (fd N) (fd N 0) (t₀ - s) Z₀ ≤ L},
            sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s
              (sdvdF (S N (t₀ - s) Z₀)) ∂(initialProductLaw (fd N 0) N) := by
        rw [← lintegral_indicator hset]
        congr 1
        funext Z₀
        rw [hHs s hs Z₀]
        by_cases hc : pathLogRatio (S N) (fd N) (fd N 0) (t₀ - s) Z₀ ≤ L
        · simp [Set.indicator, hc]
        · simp [Set.indicator, hc]
      rw [hpt]
      have hchg := sdsa_change hD hSN hu
        (fun Y : Config N => sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N))
          (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s (sdvdF Y)) hFm L
      have hmap : ∫⁻ Y, sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N))
            Ot.P t₀ s (sdvdF Y) ∂(productLaw (fd N) (t₀ - s) N)
          = ∫⁻ y, sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N))
              Ot.P t₀ s y ∂(productLaw (sdyRevG t₀ (fd N)) s N) := by
        have hm := lintegral_map (μ := productLaw (fd N) (t₀ - s) N)
          (f := fun y => sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N))
            Ot.P t₀ s y) hFy0 sdv4_F_measurable
        rw [sdv4_productLaw_map (fd N) t₀ s] at hm
        exact hm.symm
      have hbound := sdvd_perS (C' := C') hD' Ot hN2
        (fun s' hs' => hC' (softCutoffScale σ N) t₀ χ (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) hD' Ot N
          hN2 s' hs') hK hC'0 hs0
      calc ∫⁻ Z₀ in {Z₀ : Config N | pathLogRatio (S N) (fd N) (fd N 0) (t₀ - s) Z₀ ≤ L},
            sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s
              (sdvdF (S N (t₀ - s) Z₀)) ∂(initialProductLaw (fd N 0) N)
          ≤ ENNReal.ofReal (Real.exp L) * ∫⁻ Y, sdsb_F' χ (softCutoffScale σ N) (sdyRevG t₀ (fd N))
              (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s (sdvdF Y) ∂(productLaw (fd N) (t₀ - s) N) := hchg
        _ = ENNReal.ofReal (Real.exp L) * ∫⁻ y, sdsb_F' χ (softCutoffScale σ N)
              (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N)) Ot.P t₀ s y
              ∂(productLaw (sdyRevG t₀ (fd N)) s N) := by rw [hmap]
        _ ≤ ENNReal.ofReal (Real.exp L) * ENNReal.ofReal ((C' + 2 + C ^ 4) *
              (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
              * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
                + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hbound zero_le
        _ = ENNReal.ofReal (Real.exp L * ((C' + 2 + C ^ 4) * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
              * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
                + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))) :=
            (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    -- integrate over the good event
    have hmain : ∫⁻ Z₀ in G, ENNReal.ofReal |sdvdRem (S N) Ot (S N t₀ Z₀)| ∂(initialProductLaw (fd N 0) N)
        ≤ 2 * ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, ENNReal.ofReal (Real.exp L * ((C' + 2 + C ^ 4) *
            (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
            * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
              + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))) := by
      calc ∫⁻ Z₀ in G, ENNReal.ofReal |sdvdRem (S N) Ot (S N t₀ Z₀)| ∂(initialProductLaw (fd N 0) N)
          ≤ ∫⁻ Z₀ in G, 2 * (∫⁻ s : ℝ in Ioc (0:ℝ) t₀, Hn (s, Z₀)) ∂(initialProductLaw (fd N 0) N) :=
            setLIntegral_mono ((hΦ2m.const_mul 2)) hstep1
        _ ≤ ∫⁻ Z₀, 2 * (∫⁻ s : ℝ in Ioc (0:ℝ) t₀, Hn (s, Z₀)) ∂(initialProductLaw (fd N 0) N) :=
            setLIntegral_le_lintegral _ _
        _ = 2 * ∫⁻ Z₀, (∫⁻ s : ℝ in Ioc (0:ℝ) t₀, Hn (s, Z₀)) ∂(initialProductLaw (fd N 0) N) :=
            lintegral_const_mul 2 hΦ2m
        _ = 2 * ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, ∫⁻ Z₀, Hn (s, Z₀) ∂(initialProductLaw (fd N 0) N) := by rw [hswap]
        _ ≤ 2 * ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, ENNReal.ofReal (Real.exp L * ((C' + 2 + C ^ 4) *
            (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
            * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
              + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc hpers) zero_le
    -- the time integral of the constant
    have hconst : ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, ENNReal.ofReal (Real.exp L * ((C' + 2 + C ^ 4) *
            (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
            * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
              + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))))
        = ENNReal.ofReal (t₀ * (Real.exp L * ((C' + 2 + C ^ 4) *
            (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
            * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
              + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))))) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul ht₀.1.le]
    have hexp : Real.exp L = (N : ℝ) ^ (min ((1 - 3 * σ) / 4) (1 / 80)) := by
      rw [hL, sdvdGamma, Real.rpow_def_of_pos hNpos, mul_comm]
    have hsl : softLogScale σ N = Real.log (1 / softCutoffScale σ N) := rfl
    have hX0 : 0 ≤ (N : ℝ) ^ (min ((1 - 3 * σ) / 4) (1 / 80)) * ((C' + 2 + C ^ 4) *
        (1 + softLogScale σ N) ^ 4 * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
          + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))) := by
      apply mul_nonneg (Real.rpow_nonneg hNpos.le _)
      apply mul_nonneg (mul_nonneg hK0 (by positivity))
      have hd0 : 0 < softCutoffScale σ N := hD.d_pos
      have hA : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
          + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) := by
        apply add_nonneg
        · exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hd0.le _)
        · exact mul_nonneg (inv_nonneg.2 hNpos.le) (Real.rpow_nonneg hd0.le _)
      linarith [Real.rpow_nonneg hNpos.le (-1 / 2 : ℝ)]
    rw [hsl]
    have hQ0 : 0 ≤ (C' + 2 + C ^ 4) * (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
        * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
          + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)) := by
      have hd0 : 0 < softCutoffScale σ N := hD.d_pos
      have hA : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
          + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) := by
        apply add_nonneg
        · exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hd0.le _)
        · exact mul_nonneg (inv_nonneg.2 hNpos.le) (Real.rpow_nonneg hd0.le _)
      apply mul_nonneg (mul_nonneg hK0 (by positivity))
      linarith [Real.rpow_nonneg hNpos.le (-1 / 2 : ℝ)]
    calc ∫⁻ Z₀ in G, ENNReal.ofReal |sdvdRem (S N) Ot (S N t₀ Z₀)| ∂(initialProductLaw (fd N 0) N)
        ≤ 2 * ∫⁻ s : ℝ in Ioc (0:ℝ) t₀, ENNReal.ofReal (Real.exp L * ((C' + 2 + C ^ 4) *
            (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
            * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
              + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))) := hmain
      _ = ENNReal.ofReal (2 * (t₀ * (Real.exp L * ((C' + 2 + C ^ 4) *
            (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
            * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
              + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)))))) := by
          rw [hconst, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (2 * T * ((N : ℝ) ^ (min ((1 - 3 * σ) / 4) (1 / 80)) * ((C' + 2 + C ^ 4) *
            (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
            * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
              + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hexp]
          have hT : t₀ ≤ T := ht₀.2
          have hX : 0 ≤ (N : ℝ) ^ (min ((1 - 3 * σ) / 4) (1 / 80)) * ((C' + 2 + C ^ 4) *
              (1 + Real.log (1 / softCutoffScale σ N)) ^ 4
              * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
                + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))) :=
            mul_nonneg (Real.rpow_nonneg hNpos.le _) hQ0
          nlinarith [mul_le_mul_of_nonneg_right hT hX]

end RieszChaos.ProofsB

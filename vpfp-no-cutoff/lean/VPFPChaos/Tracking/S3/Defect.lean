module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S2.All
public import VPFPChaos.Tracking.S3.KernelCompare
public import VPFPChaos.Tracking.S3.RhoDominated

/-!
# Block S3, second conjunct: choosing the mollification scale (`eq:defect`)

Given an `IsData` datum, we use the spatial mollification `trkS3_mollField` and the
associated reference path `trkS3_mollPath`.  Uniform density bounds for both reference
spatial laws, together with the Lipschitz truncation `trkS3_cutK`, bound the difference
`K * rho^ε_t - E^ε_t` by two Lebesgue tail terms `O(M h)`, a coupled transport term
`O(C h⁻³ ε)` and the field approximation `O(C₀ ε)`.  Choosing `h` and the mollification
scale `ε` small at fixed `N` makes this at most `N^{-1/3}` uniformly in `ν` and the data.

Main declaration: `trkS3Defect_proved`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open scoped NNReal ENNReal

/-- The mollified field and its reference path satisfy `trkS3IsSmoothData`. -/
lemma trkS3_moll_isSmoothData {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    trkS3IsSmoothData T C₀ m κ ν fIn W (trkS3_mollField T ε hε E)
      (trkS3_mollPath hT hD hν0 ε hε) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact trkS3_mollField_contDiff hT hD ε hε t ht
  · intro t ht x
    exact trkS3_mollField_bounded hT hD ε hε t ht x
  · intro t ht x y
    exact trkS3_mollField_lip hT hD ε hε t ht x y
  · have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
      filter_upwards [wiener_ae_zero hD.wiener] with w hw
      simpa [noiseAt] using hw
    have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
    filter_upwards [hzero] with p hp
    exact trkS3_mollPath_isRef hT hD hν0 ε hε p hp
  · intro t ht
    have hcont := trkS3_mollPath_continuous_eval hT hD hν0 hν1 ε hε ht
    have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    have hmeas : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
        trkS3_mollPath hT hD hν0 ε hε p t) :=
      hcont.measurable.comp hswap
    exact hmeas.aemeasurable

/-- The frozen second conjunct of block S3, `eq:defect`. -/
theorem trkS3Defect_proved : trkS3Defect := by
  classical
  intro T C₀ m κ hT hm hκ N hN
  -- Uniform density constants for the original and mollified reference laws.
  obtain ⟨M0, hM0pos, hM0⟩ := trkS2_all.2.2 T C₀ m κ hT hm hκ
  obtain ⟨Mρ, hMρpos, hMρ⟩ := trkS3_rho_dominated (T := T) (C₀ := C₀) (m := m) (κ := κ) hT hm hκ
  let M : ℝ := max M0 Mρ
  have hMpos : 0 < M := lt_of_lt_of_le hM0pos (le_max_left _ _)
  have hMnn : 0 ≤ M := hMpos.le
  -- The Lipschitz constant of the Coulomb truncation.
  obtain ⟨Ccut, hCcutpos, hCcutlip⟩ := trkS3_cutK_lip_bound
  -- The target defect and explicit smallness parameters.
  let tgt : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
  have htgt : 0 < tgt := Real.rpow_pos_of_pos hNpos _
  let Ktail : ℝ := 4 * M * trkS3_kCUnitInt
  have hKtail : 0 ≤ Ktail := by
    dsimp [Ktail]
    exact mul_nonneg (mul_nonneg (by norm_num) hMnn) trkS3_kCUnitInt_nonneg
  let h : ℝ := tgt / (6 * (Ktail + 1))
  have hh : 0 < h := by
    dsimp [h]
    exact div_pos htgt (by nlinarith [hKtail])
  let Cnn : ℝ := max C₀ 0
  have hCnn : 0 ≤ Cnn := le_max_right _ _
  let Ktrack : ℝ := Cnn * T * Real.exp ((max 1 C₀) * T)
  have hKtrack : 0 ≤ Ktrack := by
    dsimp [Ktrack]
    exact mul_nonneg (mul_nonneg hCnn hT.le) (Real.exp_pos _).le
  let CutLip : ℝ := Ccut * h ^ (-(3 : ℝ))
  have hCutLip : 0 ≤ CutLip := by
    dsimp [CutLip]
    exact mul_nonneg hCcutpos.le (Real.rpow_nonneg hh.le _)
  let Kscale : ℝ := CutLip * Ktrack + Cnn
  have hKscale : 0 ≤ Kscale := by
    dsimp [Kscale]
    exact add_nonneg (mul_nonneg hCutLip hKtrack) hCnn
  let ε : ℝ := tgt / (3 * (Kscale + 1))
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos htgt (by nlinarith [hKscale])
  refine ⟨ε, hε, ?_⟩
  intro ν hν0 hν1 fIn W E γ hD
  have hC₀nn : 0 ≤ C₀ := by
    have h := hD.field_le 0 ⟨le_rfl, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  let Eε : ℝ → Pos → Pos := trkS3_mollField T ε hε E
  let γε : Phase × C(ℝ≥0, Pos) → ℝ → Phase := trkS3_mollPath hT hD hν0 ε hε
  have hSmooth : trkS3IsSmoothData T C₀ m κ ν fIn W Eε γε :=
    trkS3_moll_isSmoothData hT hD hν0 hν1 ε hε
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  refine ⟨Eε, γε, hSmooth, ?_, ?_⟩
  · -- Distance of the mollified field from `E`.
    intro t ht x
    have h := trkS3_mollField_sub_le hT hD ε hε t ht x
    have hcoef : C₀ ≤ 1 + C₀ := by linarith
    exact h.trans (mul_le_mul_of_nonneg_right hcoef hε.le)
  · -- The defect bound.
    intro t ht x
    -- Density domination for both laws at this time.
    have hdens_orig : trkS3_rho fIn W γ t ≤
        ENNReal.ofReal M • (volume : Measure Pos) := by
      have hb := hMρ ν hν0 hν1 fIn W E γ hD t ht
      refine hb.trans ?_
      refine Measure.le_iff.mpr fun s _hs => ?_
      simp only [smul_apply, smul_eq_mul]
      gcongr
      exact le_max_right _ _
    have hdens_delta : trkS3_rho fIn W γε t ≤
        ENNReal.ofReal M • (volume : Measure Pos) := by
      have hb := trkS3_rho_moll_le (T := T) (C₀ := C₀) (m := m) (κ := κ)
        (ν := ν) (M0 := M0) (fIn := fIn) (W := W) (E := E) (γ := γ)
        hT hν0 hν1 hD hM0pos hM0 ε hε ht
      refine hb.trans ?_
      refine Measure.le_iff.mpr fun s _hs => ?_
      simp only [smul_apply, smul_eq_mul]
      gcongr
      exact le_max_left _ _
    have hprob_orig : IsProbabilityMeasure (trkS3_rho fIn W γ t) := by
      unfold trkS3_rho
      infer_instance
    have hprob_delta : IsProbabilityMeasure (trkS3_rho fIn W γε t) := by
      unfold trkS3_rho
      infer_instance
    -- Coupled trajectory bound and its `L¹` consequence.
    have htrack_const : 0 ≤ C₀ * ε * T * Real.exp ((max 1 C₀) * T) := by
      have h1 : 0 ≤ C₀ * ε := mul_nonneg hC₀nn hε.le
      have h2 : 0 ≤ C₀ * ε * T := mul_nonneg h1 hT.le
      exact mul_nonneg h2 (Real.exp_pos _).le
    let Ltr : ℝ := C₀ * ε * T * Real.exp ((max 1 C₀) * T)
    have htraj : ∀ᵐ p ∂(oneLaw fIn W), ∀ u ∈ Icc (0 : ℝ) T,
        ‖(γ p u).1 - (γε p u).1‖ ≤ Ltr := by
      have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
        filter_upwards [wiener_ae_zero hD.wiener] with w hw
        simpa [noiseAt] using hw
      have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
        (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
      filter_upwards [hzero, hD.solves] with p hpzero hpRef u hu
      have hRefMoll : IsRef ν Eε T p.1 p.2 (γε p) :=
        trkS3_mollPath_isRef hT hD hν0 ε hε p hpzero
      have hdiff_field : ∀ r ∈ Icc (0 : ℝ) T, ∀ y : Pos,
          ‖E r y - Eε r y‖ ≤ C₀ * ε := by
        intro r hr y
        have hy := trkS3_mollField_sub_le hT hD ε hε r hr y
        simpa [Eε, norm_sub_rev] using hy
      have hdist := trkS3_isRef_dist_le hT.le hν0
        (E₁ := E) (E₂ := Eε)
        hD.field_lip
        (by
          intro r hr y z
          exact trkS3_mollField_lip hT hD ε hε r hr y z)
        hdiff_field (mul_nonneg hC₀nn hε.le)
        hpzero hpRef (by simpa [γε] using hRefMoll) u hu
      have hpos'' : ‖(γ p u).1 - (γε p u).1‖ ≤ ‖γ p u - γε p u‖ := by
        simpa using norm_fst_le (γ p u - γε p u)
      exact hpos''.trans hdist
    have hcd : ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal ‖(γε p t).1 - (γ p t).1‖ ∂(oneLaw fIn W) ≤
        ENNReal.ofReal Ltr := by
      have hmono : ∫⁻ p : Phase × C(ℝ≥0, Pos),
          ENNReal.ofReal ‖(γε p t).1 - (γ p t).1‖ ∂(oneLaw fIn W) ≤
          ∫⁻ _p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal Ltr ∂(oneLaw fIn W) := by
        refine lintegral_mono_ae ?_
        filter_upwards [htraj] with p hp
        have h := hp t ht
        have hsym : ‖(γε p t).1 - (γ p t).1‖ ≤ Ltr := by
          rw [norm_sub_rev]; exact h
        exact ENNReal.ofReal_le_ofReal hsym
      simpa [lintegral_const, measure_univ, mul_one] using hmono
    -- Measurability of the two coupled coordinates.
    have hX : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γε p t).1)
        (oneLaw fIn W) := by
      have hcont := trkS3_mollPath_continuous_eval hT hD hν0 hν1 ε hε ht
      have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
        measurable_snd.prodMk measurable_fst
      have hmeas : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
          (trkS3_mollPath hT hD hν0 ε hε p t).1) :=
        (continuous_fst.comp hcont).measurable.comp hswap
      simpa [γε] using hmeas.aemeasurable
    have hY : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
        (oneLaw fIn W) :=
      measurable_fst.comp_aemeasurable (hD.aemeasurable t ht)
    -- Difference of truncated-kernel integrals.
    have hIntDiff : ‖(∫ y : Pos,
          trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γε t)) -
        ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γ t)‖ ≤
        CutLip * Ltr := by
      have hcont_cut : Continuous (fun y : Pos => trkS3_cutK h (x - y)) :=
        (trkS3_cutK_continuous hh).comp (continuous_const.sub continuous_id)
      have hXint : ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γε t) =
          ∫ p : Phase × C(ℝ≥0, Pos),
            trkS3_cutK h (x - (γε p t).1) ∂(oneLaw fIn W) := by
        unfold trkS3_rho
        exact integral_map hX hcont_cut.measurable.aestronglyMeasurable
      have hYint : ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γ t) =
          ∫ p : Phase × C(ℝ≥0, Pos),
            trkS3_cutK h (x - (γ p t).1) ∂(oneLaw fIn W) := by
        unfold trkS3_rho
        exact integral_map hY hcont_cut.measurable.aestronglyMeasurable
      rw [hXint, hYint]
      exact trkS3_integral_cutK_sub_le (P := oneLaw fIn W) hX hY x hh hCutLip htrack_const
        (fun z w => hCcutlip h hh z w) hcd
    -- Remainder bounds from the two measures.
    have hRδ : ‖∫ y : Pos,
        (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γε t)‖ ≤
        M * (2 * h * trkS3_kCUnitInt) :=
      trkS3_norm_integral_sub_cutK_le hMnn hdens_delta x hh
    have hR : ‖∫ y : Pos,
        (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γ t)‖ ≤
        M * (2 * h * trkS3_kCUnitInt) :=
      trkS3_norm_integral_sub_cutK_le hMnn hdens_orig x hh
    -- Decompositions and field identification.
    have hconv_delta := trkS3_conv_eq_cutK_add hMnn hdens_delta x hh
    have hconv_orig := trkS3_conv_eq_cutK_add hMnn hdens_orig x hh
    have hfield : E t x = trkS3_conv (trkS3_rho fIn W γ t) x := by
      unfold trkS3_conv trkS3_rho
      exact hD.field_eq t ht x
    have hfieldErr : ‖E t x - Eε t x‖ ≤ C₀ * ε := by
      have h := trkS3_mollField_sub_le hT hD ε hε t ht x
      have hsym : E t x - Eε t x = -(Eε t x - E t x) := by abel
      rw [hsym, norm_neg]
      exact h
    -- Triangle estimate.
    let Cδ : Pos := ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γε t)
    let Rδ : Pos := ∫ y : Pos,
      (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γε t)
    let C0cut : Pos := ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γ t)
    let R0 : Pos := ∫ y : Pos,
      (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γ t)
    have hdelta_eq : trkS3_conv (trkS3_rho fIn W γε t) x = Cδ + Rδ := hconv_delta
    have horig_eq : E t x = C0cut + R0 := by
      rw [hfield, hconv_orig]
    have hsplit : trkS3_conv (trkS3_rho fIn W γε t) x - Eε t x =
        Rδ + (Cδ - C0cut) + (E t x - Eε t x) - R0 := by
      rw [hdelta_eq, horig_eq]
      abel
    have htri : ‖Rδ + (Cδ - C0cut) + (E t x - Eε t x) - R0‖ ≤
        ‖Rδ‖ + ‖Cδ - C0cut‖ + ‖E t x - Eε t x‖ + ‖R0‖ := by
      calc ‖Rδ + (Cδ - C0cut) + (E t x - Eε t x) - R0‖
          = ‖(Rδ + (Cδ - C0cut)) + ((E t x - Eε t x) - R0)‖ := by abel_nf
        _ ≤ ‖Rδ + (Cδ - C0cut)‖ + ‖(E t x - Eε t x) - R0‖ := norm_add_le _ _
        _ ≤ (‖Rδ‖ + ‖Cδ - C0cut‖) + (‖E t x - Eε t x‖ + ‖R0‖) :=
            add_le_add (norm_add_le _ _) (norm_sub_le _ _)
        _ = ‖Rδ‖ + ‖Cδ - C0cut‖ + ‖E t x - Eε t x‖ + ‖R0‖ := by abel
    -- Numerical bounds for the four terms.
    have hTailSum : ‖Rδ‖ + ‖R0‖ ≤ tgt / 6 := by
      have hsum := add_le_add hRδ hR
      have hK_eq : M * (2 * h * trkS3_kCUnitInt) + M * (2 * h * trkS3_kCUnitInt)
          = Ktail * h := by
        dsimp [Ktail]
        ring
      have hK_le : Ktail * h ≤ tgt / 6 := by
        dsimp [h]
        have hden : 0 < 6 * (Ktail + 1) := by positivity
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith [htgt.le, hKtail]
      linarith
    have hIntBound : ‖Cδ - C0cut‖ ≤ tgt / 3 := by
      have hCutL : ‖Cδ - C0cut‖ ≤ CutLip * Ltr := by simpa [Cδ, C0cut] using hIntDiff
      have hLtr_le : Ltr ≤ Ktrack * ε := by
        dsimp [Ltr, Ktrack]
        have hC0Cnn : C₀ ≤ Cnn := le_max_left _ _
        have hnon : 0 ≤ (max 1 C₀) * T := by
          have : (0 : ℝ) ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
          exact mul_nonneg this hT.le
        have h1 : C₀ * ε * T * Real.exp ((max 1 C₀) * T) ≤
            Cnn * ε * T * Real.exp ((max 1 C₀) * T) := by
          gcongr
        nlinarith [Real.exp_pos ((max 1 C₀) * T), hε.le, hT.le]
      have hCutK_le : CutLip * Ktrack * ε ≤ Kscale * ε := by
        have : CutLip * Ktrack ≤ Kscale := by
          dsimp [Kscale]; linarith [hCnn]
        exact mul_le_mul_of_nonneg_right this hε.le
      have hKscale_eps : Kscale * ε ≤ tgt / 3 := by
        dsimp [ε]
        have hden : 0 < 3 * (Kscale + 1) := by positivity
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith [htgt.le, hKscale]
      calc ‖Cδ - C0cut‖ ≤ CutLip * Ltr := hCutL
        _ ≤ CutLip * (Ktrack * ε) := mul_le_mul_of_nonneg_left hLtr_le hCutLip
        _ = CutLip * Ktrack * ε := by ring
        _ ≤ Kscale * ε := hCutK_le
        _ ≤ tgt / 3 := hKscale_eps
    have hFieldBound : ‖E t x - Eε t x‖ ≤ tgt / 3 := by
      have h1 : C₀ * ε ≤ Cnn * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
      have h2 : Cnn * ε ≤ Kscale * ε := by
        have : Cnn ≤ Kscale := by dsimp [Kscale]; linarith [mul_nonneg hCutLip hKtrack]
        exact mul_le_mul_of_nonneg_right this hε.le
      have h3 : Kscale * ε ≤ tgt / 3 := by
        dsimp [ε]
        have hden : 0 < 3 * (Kscale + 1) := by positivity
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith [htgt.le, hKscale]
      exact hfieldErr.trans (h1.trans (h2.trans h3))
    -- Sum the four bounds.
    rw [hsplit]
    calc ‖Rδ + (Cδ - C0cut) + (E t x - Eε t x) - R0‖
        ≤ ‖Rδ‖ + ‖Cδ - C0cut‖ + ‖E t x - Eε t x‖ + ‖R0‖ := htri
      _ ≤ (‖Rδ‖ + ‖R0‖) + ‖Cδ - C0cut‖ + ‖E t x - Eε t x‖ := by linarith
      _ ≤ tgt / 6 + tgt / 3 + tgt / 3 := by linarith
      _ ≤ tgt := by linarith [htgt.le]
      _ = (N : ℝ) ^ (-(1 / 3 : ℝ)) := rfl

end VPFPChaos.Tracking.S3

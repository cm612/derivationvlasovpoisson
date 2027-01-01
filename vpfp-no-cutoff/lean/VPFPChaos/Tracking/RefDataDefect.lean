module

public import VPFPChaos.Tracking.RefDataRho
public import VPFPChaos.Tracking.S3.Defect
public import VPFPChaos.Tracking.S1.PosExistence

/-!
# P3 support: the defect bound for the sharp mollified field

For the joint space-time mollification `E' = trkP3_mollField T n mm E` and its sharp
reference process `trkP3_sharpPath`, the defect `‖K * ρ'_t - E'_t‖` is bounded by
`4 M h ∫_{B_1}|K| + Ccut h^{-3} Ltr + err`, where `err` bounds `‖E - E'‖`, and `Ltr`
bounds the coupling distance `‖γ - γ'‖` by Grönwall.  This is the decomposition of the
proof of `trkS3Defect` with the spatial mollification replaced by the joint
space-time mollification.

Main declaration: `trkP3_defect_estimate`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1

set_option maxHeartbeats 800000 in
/-- The defect estimate for the joint space-time mollification. -/
lemma trkP3_defect_estimate {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ M Ccut : ℝ, 0 < M ∧ 0 < Ccut ∧
      ∀ (n mm : ℕ) {h : ℝ}, 0 < h → ∀ {err : ℝ}, 0 ≤ err →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
          ‖E t x - trkP3_mollField T n mm E t x‖ ≤ err) →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
          ‖trkP3_conv (trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t) x
              - trkP3_mollField T n mm E t x‖ ≤
            4 * M * trkS3_kCUnitInt * h +
              Ccut * h ^ (-(3 : ℝ)) * (err * T * Real.exp ((max 1 C₀) * T)) + err := by
  classical
  obtain ⟨M0, hM0pos, hM0⟩ := trkP3_rho_sharp_dominated hT hm hκ hD hν0 hν1
  obtain ⟨Mρ, hMρpos, hMρ⟩ := trkS3_rho_dominated (T := T) (C₀ := C₀) (m := m) (κ := κ)
    hT hm hκ
  let M : ℝ := max M0 Mρ
  have hMpos : 0 < M := lt_of_lt_of_le hM0pos (le_max_left _ _)
  have hMnn : 0 ≤ M := hMpos.le
  obtain ⟨Ccut, hCcutpos, hCcutlip⟩ := trkS3_cutK_lip_bound
  have hC₀nn : 0 ≤ C₀ := by
    have hb := hD.field_le 0 ⟨le_refl 0, hT.le⟩ 0
    exact (norm_nonneg _).trans hb
  refine ⟨M, Ccut, hMpos, hCcutpos, ?_⟩
  intro n mm h hh err herr0 hErr t ht x
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  -- density domination for both laws at this time
  have hdens_orig : trkP3_rho fIn W γ t ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
    have hb := hMρ ν hν0 hν1 fIn W E γ hD t ht
    refine hb.trans ?_
    refine Measure.le_iff.mpr fun s _hs => ?_
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact le_max_right _ _
  have hdens_sharp : trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t ≤
      ENNReal.ofReal M • (volume : Measure Pos) := by
    have hb := hM0 n mm t ht
    refine hb.trans ?_
    refine Measure.le_iff.mpr fun s _hs => ?_
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact le_max_left _ _
  have hprob_orig : IsProbabilityMeasure (trkP3_rho fIn W γ t) := by
    unfold trkP3_rho
    infer_instance
  have hprob_sharp : IsProbabilityMeasure
      (trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t) := by
    unfold trkP3_rho
    infer_instance
  -- coupling distance of the two reference paths
  let Ltr : ℝ := err * T * Real.exp ((max 1 C₀) * T)
  have hLtr_nn : 0 ≤ Ltr :=
    mul_nonneg (mul_nonneg herr0 hT.le) (Real.exp_pos _).le
  have htraj : ∀ᵐ p ∂(oneLaw fIn W), ∀ u ∈ Icc (0 : ℝ) T,
      ‖(γ p u).1 - (trkP3_sharpPath hT hD hν0 n mm p u).1‖ ≤ Ltr := by
    have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
      filter_upwards [wiener_ae_zero hD.wiener] with w hw
      simpa [noiseAt] using hw
    have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
    filter_upwards [hzero, hD.solves] with p hpzero hpRef u hu
    have hRefSharp : IsRef ν (trkP3_mollField T n mm E) T p.1 p.2
        (trkP3_sharpPath hT hD hν0 n mm p) :=
      trkP3_sharpPath_isRef hT hD hν0 n mm p hpzero
    have hlipSharp : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
        ‖trkP3_mollField T n mm E r x - trkP3_mollField T n mm E r y‖ ≤ C₀ * ‖x - y‖ :=
      fun r _ x y => trkP3_mollField_lip hT hD n mm r x y
    have hdist := trkS3_isRef_dist_le hT.le hν0 hD.field_lip hlipSharp hErr herr0
      hpzero hpRef hRefSharp u hu
    have hpos'' : ‖(γ p u).1 - (trkP3_sharpPath hT hD hν0 n mm p u).1‖ ≤
        ‖γ p u - trkP3_sharpPath hT hD hν0 n mm p u‖ :=
      norm_fst_le (γ p u - trkP3_sharpPath hT hD hν0 n mm p u)
    exact hpos''.trans (by simpa [Ltr] using hdist)
  have hcd : ∫⁻ p : Phase × C(ℝ≥0, Pos),
      ENNReal.ofReal ‖(trkP3_sharpPath hT hD hν0 n mm p t).1 - (γ p t).1‖
        ∂(oneLaw fIn W) ≤ ENNReal.ofReal Ltr := by
    have hmono : ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal ‖(trkP3_sharpPath hT hD hν0 n mm p t).1 - (γ p t).1‖
          ∂(oneLaw fIn W) ≤
        ∫⁻ _p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal Ltr ∂(oneLaw fIn W) := by
      refine lintegral_mono_ae ?_
      filter_upwards [htraj] with p hp
      have h := hp t ht
      have hsym : ‖(trkP3_sharpPath hT hD hν0 n mm p t).1 - (γ p t).1‖ ≤ Ltr := by
        rw [norm_sub_rev]; exact h
      exact ENNReal.ofReal_le_ofReal hsym
    simpa [lintegral_const, measure_univ, mul_one] using hmono
  -- measurability of the two coupled coordinates
  have hX : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) =>
      (trkP3_sharpPath hT hD hν0 n mm p t).1) (oneLaw fIn W) := by
    have hcont := trkP3_sharpPath_continuous_eval hT hD hν0 hν1 n mm ht
    have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    have hmeas : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
        (trkP3_sharpPath hT hD hν0 n mm p t).1) := by
      have h1 : Measurable (fun q : C(ℝ≥0, Pos) × Phase =>
          (trkP3_sharpPath hT hD hν0 n mm (q.2, q.1) t).1) :=
        (continuous_fst.comp hcont).measurable
      exact h1.comp hswap
    exact hmeas.aemeasurable
  have hY : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
      (oneLaw fIn W) :=
    measurable_fst.comp_aemeasurable (hD.aemeasurable t ht)
  -- difference of truncated-kernel integrals
  have hIntDiff : ‖(∫ y : Pos,
        trkS3_cutK h (x - y) ∂(trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t)) -
      ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkP3_rho fIn W γ t)‖ ≤
      Ccut * h ^ (-(3 : ℝ)) * Ltr := by
    have hCutLip_nn : 0 ≤ Ccut * h ^ (-(3 : ℝ)) :=
      mul_nonneg hCcutpos.le (Real.rpow_nonneg hh.le _)
    have hcont_cut : Continuous (fun y : Pos => trkS3_cutK h (x - y)) :=
      (trkS3_cutK_continuous hh).comp (continuous_const.sub continuous_id)
    have hXint : ∫ y : Pos, trkS3_cutK h (x - y)
        ∂(trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t) =
        ∫ p : Phase × C(ℝ≥0, Pos),
          trkS3_cutK h (x - (trkP3_sharpPath hT hD hν0 n mm p t).1)
            ∂(oneLaw fIn W) := by
      unfold trkP3_rho
      exact integral_map hX hcont_cut.measurable.aestronglyMeasurable
    have hYint : ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkP3_rho fIn W γ t) =
        ∫ p : Phase × C(ℝ≥0, Pos),
          trkS3_cutK h (x - (γ p t).1) ∂(oneLaw fIn W) := by
      unfold trkP3_rho
      exact integral_map hY hcont_cut.measurable.aestronglyMeasurable
    rw [hXint, hYint]
    exact trkS3_integral_cutK_sub_le (P := oneLaw fIn W) hX hY x hh hCutLip_nn hLtr_nn
      (fun z w => hCcutlip h hh z w) hcd
  -- remainder bounds
  have hRδ : ‖∫ y : Pos,
      (kC (x - y) - trkS3_cutK h (x - y))
        ∂(trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t)‖ ≤
      M * (2 * h * trkS3_kCUnitInt) :=
    trkS3_norm_integral_sub_cutK_le hMnn hdens_sharp x hh
  have hR : ‖∫ y : Pos, (kC (x - y) - trkS3_cutK h (x - y))
      ∂(trkP3_rho fIn W γ t)‖ ≤
      M * (2 * h * trkS3_kCUnitInt) :=
    trkS3_norm_integral_sub_cutK_le hMnn hdens_orig x hh
  have hconv_sharp := trkS3_conv_eq_cutK_add hMnn hdens_sharp x hh
  have hconv_orig := trkS3_conv_eq_cutK_add hMnn hdens_orig x hh
  have hfield : E t x = trkS3_conv (trkP3_rho fIn W γ t) x := by
    have h := hD.field_eq t ht x
    simpa [trkP3_conv, trkP3_rho, trkS3_conv, trkS3_rho] using h
  let Cδ : Pos := ∫ y : Pos, trkS3_cutK h (x - y)
    ∂(trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t)
  let Rδ : Pos := ∫ y : Pos,
    (kC (x - y) - trkS3_cutK h (x - y))
      ∂(trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t)
  let C0cut : Pos := ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkP3_rho fIn W γ t)
  let R0 : Pos := ∫ y : Pos,
    (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkP3_rho fIn W γ t)
  have hdelta_eq : trkP3_conv (trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t) x =
      Cδ + Rδ := hconv_sharp
  have horig_eq : E t x = C0cut + R0 := by
    rw [hfield, hconv_orig]
  have hsplit : trkP3_conv (trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t) x
      - trkP3_mollField T n mm E t x =
      Rδ + (Cδ - C0cut) + (E t x - trkP3_mollField T n mm E t x) - R0 := by
    rw [hdelta_eq, horig_eq]
    abel
  have htri : ‖Rδ + (Cδ - C0cut) + (E t x - trkP3_mollField T n mm E t x) - R0‖ ≤
      ‖Rδ‖ + ‖Cδ - C0cut‖ + ‖E t x - trkP3_mollField T n mm E t x‖ + ‖R0‖ := by
    calc ‖Rδ + (Cδ - C0cut) + (E t x - trkP3_mollField T n mm E t x) - R0‖
        = ‖(Rδ + (Cδ - C0cut)) +
            ((E t x - trkP3_mollField T n mm E t x) - R0)‖ := by abel_nf
      _ ≤ ‖Rδ + (Cδ - C0cut)‖ +
          ‖(E t x - trkP3_mollField T n mm E t x) - R0‖ := norm_add_le _ _
      _ ≤ (‖Rδ‖ + ‖Cδ - C0cut‖) +
          (‖E t x - trkP3_mollField T n mm E t x‖ + ‖R0‖) :=
          add_le_add (norm_add_le _ _) (norm_sub_le _ _)
      _ = ‖Rδ‖ + ‖Cδ - C0cut‖ + ‖E t x - trkP3_mollField T n mm E t x‖ + ‖R0‖ := by
          abel
  have hIntBound : ‖Cδ - C0cut‖ ≤ Ccut * h ^ (-(3 : ℝ)) * Ltr := by
    simpa [Cδ, C0cut] using hIntDiff
  have hErrB : ‖E t x - trkP3_mollField T n mm E t x‖ ≤ err := hErr t ht x
  rw [hsplit]
  calc ‖Rδ + (Cδ - C0cut) + (E t x - trkP3_mollField T n mm E t x) - R0‖
      ≤ ‖Rδ‖ + ‖Cδ - C0cut‖ + ‖E t x - trkP3_mollField T n mm E t x‖ + ‖R0‖ := htri
    _ ≤ M * (2 * h * trkS3_kCUnitInt) +
          Ccut * h ^ (-(3 : ℝ)) * Ltr + err +
          M * (2 * h * trkS3_kCUnitInt) := by
        have hRδ' : ‖Rδ‖ ≤ M * (2 * h * trkS3_kCUnitInt) := by
          simpa [Rδ] using hRδ
        have hR0' : ‖R0‖ ≤ M * (2 * h * trkS3_kCUnitInt) := by
          simpa [R0] using hR
        linarith
    _ = 4 * M * trkS3_kCUnitInt * h +
          Ccut * h ^ (-(3 : ℝ)) * (err * T * Real.exp ((max 1 C₀) * T)) + err := by
        dsimp only [Ltr]
        ring

end VPFPChaos.Tracking.P3

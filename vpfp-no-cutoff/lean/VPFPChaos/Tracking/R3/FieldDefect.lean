module

public import VPFPChaos.Tracking.R3.KernelTools
public import VPFPChaos.Tracking.R1.FinalPointwise
public import VPFPChaos.Tracking.S1.PosExistence

/-!
# Block R3: the defect estimate for the original reference field

For `IsData` we have `E t x = ∫ y, kC (x - y) ∂ρ_t`.  We show that the
mollified field `K * φ_ℓ * ρ_t` approximates `E t` uniformly to `O(ℓ)`,
with constant the `IsData` Lipschitz constant `C₀`.  This is the hypothesis
of `trkR1Sample` needed in the proof of `trkR3Epath`; no smooth-field
assumption is used.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.R1

/-- `IsData` forces the Lipschitz constant `C₀` to be nonnegative. -/
lemma trkR3_data_C0_nonneg {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    0 ≤ C0 := by
  have h := hD.field_lip t ht (0 : Pos) trkA1_e1
  have hnorm : ‖(0 : Pos) - trkA1_e1‖ = 1 := by
    rw [zero_sub, norm_neg, trkA1_e1_norm]
  rw [hnorm, mul_one] at h
  exact (norm_nonneg (E t 0 - E t trkA1_e1)).trans h

/-- The frozen defect estimate for the original `IsData` field:
`‖K * φ_ℓ * ρ_t - E_t‖_∞ ≤ C₀ ℓ`. -/
theorem trkR3_defect_bound {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {φ : Pos → ℝ}
    (hφ : trkR1IsMollifier φ) {N : ℕ} (hN : 2 ≤ N) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
          (trkR2Rho fIn W γ t) x - E t x‖ ≤
        C0 * trkR1Ell N := by
  haveI hInit : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI hW : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hLaw : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have hψ_cont : Continuous (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z) := by
    simpa [trkR1_mollify_eq_phiA] using
      (trkA1_phiA_contDiff hA1 (trkR1Ell N)).continuous
  have hψ_nn : ∀ z : Pos, 0 ≤ trkR1Mollify φ (trkR1Ell N) z := by
    intro z
    rw [trkR1_mollify_eq_phiA]
    exact trkA1_phiA_nonneg hA1 hℓpos z
  have hψ_supp : ∀ z : Pos, trkR1Mollify φ (trkR1Ell N) z ≠ 0 →
      ‖z‖ ≤ trkR1Ell N / 2 := by
    intro z hz
    rw [trkR1_mollify_eq_phiA] at hz
    exact trkA1_phiA_support hA1 hℓpos hz
  have hψ_integral : ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z = 1 := by
    rw [trkR1_mollify_eq_phiA, trkA1_phiA_integral hA1 hℓpos]
  have hψ_int : Integrable (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z) volume := by
    rw [trkR1_mollify_eq_phiA]
    exact trkA1_phiA_integrable hA1 hℓpos
  intro t ht x
  have hC0_nonneg : 0 ≤ C0 := trkR3_data_C0_nonneg hD ht
  haveI hRho : IsProbabilityMeasure (trkR2Rho fIn W γ t) := by
    unfold trkR2Rho
    infer_instance
  -- Step 1: replace the convolution by the φ_ℓ-average of E_t.
  have hconvE : trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
        (trkR2Rho fIn W γ t) x =
      ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • E t (x - z) := by
    rw [trkR3_convMeasure_eq_integral hφ hℓpos x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hfield : (∫ y : Pos, kC ((x - z) - y) ∂(trkR2Rho fIn W γ t)) =
        E t (x - z) := by
      simpa [trkR2Rho] using (hD.field_eq t ht (x - z)).symm
    rw [hfield]
  -- Step 2: integrability of the averaged field and of the comparison term.
  have hEcont : Continuous (E t) :=
    trkR1_continuous_of_lipschitz hC0_nonneg (hD.field_lip t ht)
  have hE_bound : ∀ y : Pos, ‖E t y‖ ≤ C0 := hD.field_le t ht
  have hψE_meas : AEStronglyMeasurable
      (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z • E t (x - z)) volume := by
    have h1 : AEStronglyMeasurable (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z) volume :=
      hψ_cont.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Pos => E t (x - z)) volume :=
      hEcont.comp (continuous_const.sub continuous_id) |>.aestronglyMeasurable
    exact h1.smul h2
  have hψE_int : Integrable
      (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z • E t (x - z)) volume := by
    refine Integrable.mono' (hψ_int.const_mul C0) hψE_meas
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn z)]
    calc trkR1Mollify φ (trkR1Ell N) z * ‖E t (x - z)‖
        ≤ trkR1Mollify φ (trkR1Ell N) z * C0 :=
          mul_le_mul_of_nonneg_left (hE_bound (x - z)) (hψ_nn z)
      _ = C0 * trkR1Mollify φ (trkR1Ell N) z := by ring
  have hψconst_int : Integrable
      (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z • E t x) volume :=
    hψ_int.smul_const (E t x)
  have hψconst_integral :
      ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • E t x = E t x := by
    rw [integral_smul_const (μ := volume) (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z) (E t x)]
    rw [hψ_integral, one_smul]
  -- Step 3: `conv - E x = ∫ ψ(z) • (E(x-z) - E x)`.
  have hsub_eq :
      (∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • E t (x - z)) - E t x =
        ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • (E t (x - z) - E t x) := by
    calc (∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • E t (x - z)) - E t x
        = (∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • E t (x - z)) -
            ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • E t x := by
          rw [hψconst_integral]
      _ = ∫ z : Pos, (trkR1Mollify φ (trkR1Ell N) z • E t (x - z) -
            trkR1Mollify φ (trkR1Ell N) z • E t x) :=
          (integral_sub hψE_int hψconst_int).symm
      _ = ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • (E t (x - z) - E t x) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [smul_sub]
  have hG_int : Integrable (fun z : Pos =>
      trkR1Mollify φ (trkR1Ell N) z • (E t (x - z) - E t x)) volume := by
    have h := hψE_int.sub hψconst_int
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    rw [smul_sub]
  -- Step 4: norm estimates.
  rw [hconvE, hsub_eq]
  have hnorm_step : ‖∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z •
        (E t (x - z) - E t x)‖ ≤
      ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z * ‖E t (x - z) - E t x‖ := by
    calc ‖∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z • (E t (x - z) - E t x)‖
        ≤ ∫ z : Pos, ‖trkR1Mollify φ (trkR1Ell N) z • (E t (x - z) - E t x)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z * ‖E t (x - z) - E t x‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn z)]
  have hψz_int : Integrable (fun z : Pos => trkR1Mollify φ (trkR1Ell N) z * ‖z‖) volume := by
    refine Integrable.mono' (hψ_int.const_mul (trkR1Ell N / 2)) ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact (hψ_cont.measurable.mul continuous_norm.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ_nn z) (norm_nonneg z))]
      by_cases h0 : trkR1Mollify φ (trkR1Ell N) z = 0
      · simp [h0]
      · have hle := hψ_supp z h0
        calc trkR1Mollify φ (trkR1Ell N) z * ‖z‖
            ≤ trkR1Mollify φ (trkR1Ell N) z * (trkR1Ell N / 2) :=
              mul_le_mul_of_nonneg_left hle (hψ_nn z)
          _ = trkR1Ell N / 2 * trkR1Mollify φ (trkR1Ell N) z := by ring
  have hψz_integral_le :
      ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z * ‖z‖ ≤ trkR1Ell N / 2 := by
    have hmono := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => mul_nonneg (hψ_nn z) (norm_nonneg z))
      (hψ_int.const_mul (trkR1Ell N / 2))
      (Filter.Eventually.of_forall fun z => ?_)
    swap
    · by_cases h0 : trkR1Mollify φ (trkR1Ell N) z = 0
      · simp [h0]
      · have hle := hψ_supp z h0
        calc trkR1Mollify φ (trkR1Ell N) z * ‖z‖
            ≤ trkR1Mollify φ (trkR1Ell N) z * (trkR1Ell N / 2) :=
              mul_le_mul_of_nonneg_left hle (hψ_nn z)
          _ = trkR1Ell N / 2 * trkR1Mollify φ (trkR1Ell N) z := by ring
    calc ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z * ‖z‖
        ≤ ∫ z : Pos, trkR1Ell N / 2 * trkR1Mollify φ (trkR1Ell N) z := hmono
      _ = trkR1Ell N / 2 * ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z :=
          integral_const_mul _ _
      _ = trkR1Ell N / 2 := by rw [hψ_integral, mul_one]
  have hpt_bound : ∀ z : Pos, trkR1Mollify φ (trkR1Ell N) z * ‖E t (x - z) - E t x‖ ≤
      C0 * (trkR1Mollify φ (trkR1Ell N) z * ‖z‖) := by
    intro z
    have hlip := hD.field_lip t ht (x - z) x
    have harg : ‖(x - z) - x‖ = ‖z‖ := by
      rw [show (x - z) - x = -z by abel, norm_neg]
    rw [harg] at hlip
    calc trkR1Mollify φ (trkR1Ell N) z * ‖E t (x - z) - E t x‖
        ≤ trkR1Mollify φ (trkR1Ell N) z * (C0 * ‖z‖) :=
          mul_le_mul_of_nonneg_left hlip (hψ_nn z)
      _ = C0 * (trkR1Mollify φ (trkR1Ell N) z * ‖z‖) := by ring
  have hψzG_int : Integrable (fun z : Pos =>
      trkR1Mollify φ (trkR1Ell N) z * ‖E t (x - z) - E t x‖) volume :=
    hG_int.norm.congr (Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn z)])
  have hmono2 : ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z * ‖E t (x - z) - E t x‖ ≤
      ∫ z : Pos, C0 * (trkR1Mollify φ (trkR1Ell N) z * ‖z‖) :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => mul_nonneg (hψ_nn z) (norm_nonneg _))
      (hψz_int.const_mul C0)
      (Filter.Eventually.of_forall hpt_bound)
  have hfinal : ∫ z : Pos, C0 * (trkR1Mollify φ (trkR1Ell N) z * ‖z‖) ≤
      C0 * trkR1Ell N := by
    rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left hψz_integral_le hC0_nonneg
    calc C0 * ∫ z : Pos, trkR1Mollify φ (trkR1Ell N) z * ‖z‖
        ≤ C0 * (trkR1Ell N / 2) := this
      _ ≤ C0 * trkR1Ell N := by nlinarith [hC0_nonneg, hℓpos]
  exact le_trans hnorm_step (le_trans hmono2 hfinal)

end VPFPChaos.Tracking.R3

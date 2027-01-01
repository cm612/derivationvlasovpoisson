module

public import VPFPChaos.Tracking.Interface.V2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# V2 linear change-of-measure estimate

Proves the first V2 conjunct `trkV2Linear`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.V2

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- Integrability of a nonnegative a.e. real function from a finite lintegral of its `ofReal`. -/
lemma trkV2_integrable_of_lintegral_ofReal_ne_top {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} {f : Ω → ℝ} (hf : AEMeasurable f Q)
    (hfin : (∫⁻ ω, ENNReal.ofReal (f ω) ∂Q) ≠ ∞)
    (hnn : ∀ᵐ ω ∂Q, 0 ≤ f ω) : Integrable f Q := by
  have h := integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal hfin
  refine h.congr ?_
  filter_upwards [hnn] with ω hω
  exact ENNReal.toReal_ofReal hω

/-- The Bochner integral of a nonnegative a.e. real function equals the `toReal` of the
lintegral of its `ofReal`. -/
lemma trkV2_integral_eq_toReal_lintegral {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} {f : Ω → ℝ} (hf : AEMeasurable f Q)
    (hfin : (∫⁻ ω, ENNReal.ofReal (f ω) ∂Q) ≠ ∞)
    (hnn : ∀ᵐ ω ∂Q, 0 ≤ f ω) :
    ∫ ω, f ω ∂Q = (∫⁻ ω, ENNReal.ofReal (f ω) ∂Q).toReal := by
  rw [← integral_toReal hf.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hnn] with ω hω
  exact (ENNReal.toReal_ofReal hω).symm

/-- First `eq:linear` inequality in Bochner-integral form, under a finite energy lintegral:
`∫ |Z - 1 - M| ≤ ∫ U`. -/
lemma trkV2_integral_abs_le {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} {A : Set Ω} {M U Z : Ω → ℝ}
    (h : trkV2GaussianFacts Q A M U Z)
    (hUfin : (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) ≠ ∞) :
    (∫ ω, |Z ω - 1 - M ω| ∂Q) ≤ ∫ ω, U ω ∂Q := by
  rcases h with ⟨hQ, hA, hMint, hUaem, hZaem, hMmean, hZlin, hUnn, hZnn, hMU, hdef⟩
  haveI : IsProbabilityMeasure Q := hQ
  have hZfin : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q) ≠ ∞ := by
    rw [hZlin]; exact ENNReal.one_ne_top
  have hUint : Integrable U Q :=
    trkV2_integrable_of_lintegral_ofReal_ne_top hUaem hUfin hUnn
  have hZint : Integrable Z Q :=
    trkV2_integrable_of_lintegral_ofReal_ne_top hZaem hZfin hZnn
  have h1int : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const (1 : ℝ)
  have hXint : Integrable (fun ω => Z ω - 1 - M ω) Q :=
    (hZint.sub h1int).sub hMint
  have hZeq : (∫ ω, Z ω ∂Q) = 1 := by
    rw [trkV2_integral_eq_toReal_lintegral hZaem hZfin hZnn, hZlin]
    simp
  have h1eq : (∫ _ : Ω, (1 : ℝ) ∂Q) = 1 := by
    rw [integral_const]
    simp [measureReal_def]
  have hXmean : (∫ ω, (Z ω - 1 - M ω) ∂Q) = 0 := by
    have hA : (∫ ω, (Z ω - 1 - M ω) ∂Q) =
        (∫ ω, (Z ω - 1) ∂Q) - ∫ ω, M ω ∂Q := by
      simpa only [Pi.sub_apply, Pi.one_apply] using
        (integral_sub (hZint.sub h1int) hMint)
    have hB : (∫ ω, (Z ω - 1) ∂Q) = (∫ ω, Z ω ∂Q) - ∫ _ : Ω, (1 : ℝ) ∂Q := by
      simpa only [Pi.sub_apply, Pi.one_apply] using (integral_sub hZint h1int)
    rw [hA, hB, hZeq, h1eq, hMmean]
    ring
  have hle : ∀ᵐ ω ∂Q, |Z ω - 1 - M ω| ≤ (Z ω - 1 - M ω) + U ω := by
    filter_upwards [hdef, hUnn] with ω hd hu
    have hneg : -(Z ω - 1 - M ω) ≤ U ω / 2 :=
      le_trans (le_max_right (0 : ℝ) (-(Z ω - 1 - M ω))) hd
    rw [abs_le]
    constructor <;> linarith
  have hmono : (∫ ω, |Z ω - 1 - M ω| ∂Q) ≤
      ∫ ω, ((Z ω - 1 - M ω) + U ω) ∂Q :=
    integral_mono_ae hXint.abs (hXint.add hUint) hle
  have hadd : (∫ ω, ((Z ω - 1 - M ω) + U ω) ∂Q) = ∫ ω, U ω ∂Q := by
    rw [integral_add hXint hUint, hXmean, zero_add]
  rw [← hadd]
  exact hmono

/-- First `eq:linear` inequality in lintegral form: `E|Z - 1 - M| ≤ E U`. -/
lemma trkV2_lintegral_abs_le {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} {A : Set Ω} {M U Z : Ω → ℝ}
    (h : trkV2GaussianFacts Q A M U Z) :
    (∫⁻ ω, ENNReal.ofReal |Z ω - 1 - M ω| ∂Q) ≤
      ∫⁻ ω, ENNReal.ofReal (U ω) ∂Q := by
  rcases h with ⟨hQ, hA, hMint, hUaem, hZaem, hMmean, hZlin, hUnn, hZnn, hMU, hdef⟩
  haveI : IsProbabilityMeasure Q := hQ
  by_cases hUtop : (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) = ∞
  · simp [hUtop]
  have hreal := trkV2_integral_abs_le ⟨hQ, hA, hMint, hUaem, hZaem, hMmean, hZlin, hUnn, hZnn, hMU, hdef⟩ hUtop
  have hZfin : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q) ≠ ∞ := by
    rw [hZlin]; exact ENNReal.one_ne_top
  have hUint : Integrable U Q :=
    trkV2_integrable_of_lintegral_ofReal_ne_top hUaem hUtop hUnn
  have hZint : Integrable Z Q :=
    trkV2_integrable_of_lintegral_ofReal_ne_top hZaem hZfin hZnn
  have h1int : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const (1 : ℝ)
  have hXint : Integrable (fun ω => Z ω - 1 - M ω) Q :=
    (hZint.sub h1int).sub hMint
  have hXabs_eq := ofReal_integral_eq_lintegral_ofReal hXint.abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hU_eq := ofReal_integral_eq_lintegral_ofReal hUint hUnn
  rw [← hXabs_eq, ← hU_eq]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Second `eq:linear` inequality: `E[Z 1_A] ≤ Q(A) + sqrt(Q(A) E U) + E U`. -/
lemma trkV2_setLIntegral_Z_le {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} {A : Set Ω} {M U Z : Ω → ℝ}
    (h : trkV2GaussianFacts Q A M U Z) :
    (∫⁻ ω in A, ENNReal.ofReal (Z ω) ∂Q) ≤
      Q A + (Q A * (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q)) ^ (1 / 2 : ℝ)
        + ∫⁻ ω, ENNReal.ofReal (U ω) ∂Q := by
  rcases h with ⟨hQ, hA, hMint, hUaem, hZaem, hMmean, hZlin, hUnn, hZnn, hMU, hdef⟩
  haveI : IsProbabilityMeasure Q := hQ
  by_cases hUtop : (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) = ∞
  · simp [hUtop]
  have hZfin : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q) ≠ ∞ := by
    rw [hZlin]; exact ENNReal.one_ne_top
  have hZint : Integrable Z Q :=
    trkV2_integrable_of_lintegral_ofReal_ne_top hZaem hZfin hZnn
  have h1int : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const (1 : ℝ)
  have hXint : Integrable (fun ω => Z ω - 1 - M ω) Q :=
    (hZint.sub h1int).sub hMint
  let FM : Ω → ENNReal := fun ω => ENNReal.ofReal |M ω|
  let FX : Ω → ENNReal := fun ω => ENNReal.ofReal |Z ω - 1 - M ω|
  have hFM_aem : AEMeasurable FM (Q.restrict A) :=
    (hMint.abs.aemeasurable.ennreal_ofReal).mono_measure Measure.restrict_le_self
  have hFX_aem : AEMeasurable FX (Q.restrict A) :=
    (hXint.abs.aemeasurable.ennreal_ofReal).mono_measure Measure.restrict_le_self
  have hZ_le : ∀ ω, ENNReal.ofReal (Z ω) ≤ 1 + FM ω + FX ω := by
    intro ω
    have hreal : Z ω ≤ 1 + |M ω| + |Z ω - 1 - M ω| := by
      have hM : M ω ≤ |M ω| := le_abs_self (M ω)
      have hX : Z ω - 1 - M ω ≤ |Z ω - 1 - M ω| := le_abs_self _
      calc Z ω = 1 + M ω + (Z ω - 1 - M ω) := by ring
        _ ≤ 1 + |M ω| + |Z ω - 1 - M ω| := by linarith
    calc ENNReal.ofReal (Z ω)
        ≤ ENNReal.ofReal (1 + |M ω| + |Z ω - 1 - M ω|) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = 1 + FM ω + FX ω := by
          rw [show (1 : ℝ) + |M ω| + |Z ω - 1 - M ω| =
              (1 + |M ω|) + |Z ω - 1 - M ω| by ring]
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
          simp [FM, FX]
  have hstep1 : (∫⁻ ω in A, ENNReal.ofReal (Z ω) ∂Q) ≤
      ∫⁻ ω in A, (1 + FM ω + FX ω) ∂Q := lintegral_mono hZ_le
  have hsplit : (∫⁻ ω in A, (1 + FM ω + FX ω) ∂Q) =
      (∫⁻ ω in A, (1 : ENNReal) ∂Q) + (∫⁻ ω in A, FM ω ∂Q)
        + (∫⁻ ω in A, FX ω ∂Q) := by
    have h1 : (∫⁻ ω in A, (1 + FM ω + FX ω) ∂Q) =
        (∫⁻ ω in A, ((1 : ENNReal) + FM ω) ∂Q) + ∫⁻ ω in A, FX ω ∂Q := by
      simpa only [Pi.add_apply] using
        (lintegral_add_left' (μ := Q.restrict A)
          (f := fun ω => (1 : ENNReal) + FM ω) (g := FX)
          (aemeasurable_const.add hFM_aem))
    have h2 : (∫⁻ ω in A, ((1 : ENNReal) + FM ω) ∂Q) =
        (∫⁻ ω in A, (1 : ENNReal) ∂Q) + ∫⁻ ω in A, FM ω ∂Q := by
      simpa only [Pi.add_apply] using
        (lintegral_add_left' (μ := Q.restrict A)
          (f := fun _ : Ω => (1 : ENNReal)) (g := FM) aemeasurable_const)
    rw [h1, h2]
  have hconstA : (∫⁻ ω in A, (1 : ENNReal) ∂Q) = Q A := by
    rw [setLIntegral_const, one_mul]
  have hFM_bound : (∫⁻ ω in A, FM ω ∂Q) ≤
      (Q A * (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q)) ^ (1 / 2 : ℝ) := by
    let G : Ω → ENNReal := fun _ => 1
    have hG_aem : AEMeasurable G (Q.restrict A) := aemeasurable_const
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := Q.restrict A)
      ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
      (f := FM) (g := G) hFM_aem hG_aem
    have hleft : (∫⁻ ω : Ω, (FM * G) ω ∂(Q.restrict A)) =
        ∫⁻ ω in A, FM ω ∂Q := by
      simp [G, Pi.mul_apply]
    have hpowM : (∫⁻ ω : Ω, FM ω ^ (2 : ℝ) ∂(Q.restrict A)) =
        ∫⁻ ω in A, ENNReal.ofReal ((M ω) ^ 2) ∂Q := by
      rw [← lintegral_indicator hA (fun ω => FM ω ^ (2 : ℝ))]
      rw [← lintegral_indicator hA (fun ω => ENNReal.ofReal ((M ω) ^ 2))]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω, FM]
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        congr 1
        rw [Real.rpow_two, sq_abs]
      · simp [indicator_of_notMem hω]
    have hpowone : (∫⁻ ω : Ω, G ω ^ (2 : ℝ) ∂(Q.restrict A)) =
        Q A := by
      simp [G, setLIntegral_const]
    rw [hleft, hpowM, hpowone] at hholder
    have hM2_le : (∫⁻ ω in A, ENNReal.ofReal ((M ω) ^ 2) ∂Q) ≤
        ∫⁻ ω, ENNReal.ofReal (U ω) ∂Q := by
      calc (∫⁻ ω in A, ENNReal.ofReal ((M ω) ^ 2) ∂Q)
          ≤ ∫⁻ ω, ENNReal.ofReal ((M ω) ^ 2) ∂Q :=
            setLIntegral_le_lintegral A _
        _ = ∫⁻ ω, ENNReal.ofReal (U ω) ∂Q := hMU
    have hpow_le : (∫⁻ ω in A, ENNReal.ofReal ((M ω) ^ 2) ∂Q) ^ (1 / 2 : ℝ) ≤
        (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hM2_le (by norm_num)
    calc (∫⁻ ω in A, FM ω ∂Q)
        ≤ (∫⁻ ω in A, ENNReal.ofReal ((M ω) ^ 2) ∂Q) ^ (1 / 2 : ℝ)
            * (Q A) ^ (1 / 2 : ℝ) := hholder
      _ ≤ (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) ^ (1 / 2 : ℝ) * (Q A) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = (Q A) ^ (1 / 2 : ℝ) * (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) ^ (1 / 2 : ℝ) := by
          rw [mul_comm]
      _ = (Q A * (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q)) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg (Q A)
            (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) (by norm_num)]
  have hFX_bound : (∫⁻ ω in A, FX ω ∂Q) ≤
      ∫⁻ ω, ENNReal.ofReal (U ω) ∂Q :=
    le_trans (setLIntegral_le_lintegral A FX) (trkV2_lintegral_abs_le ⟨hQ, hA, hMint, hUaem, hZaem, hMmean, hZlin, hUnn, hZnn, hMU, hdef⟩)
  calc (∫⁻ ω in A, ENNReal.ofReal (Z ω) ∂Q)
      ≤ ∫⁻ ω in A, (1 + FM ω + FX ω) ∂Q := hstep1
    _ = Q A + (∫⁻ ω in A, FM ω ∂Q) + (∫⁻ ω in A, FX ω ∂Q) := by
        rw [hsplit, hconstA]
    _ ≤ Q A + (Q A * (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q)) ^ (1 / 2 : ℝ)
          + ∫⁻ ω, ENNReal.ofReal (U ω) ∂Q := by
        gcongr

/-- The first V2 target, `eq:linear`. -/
theorem trkV2_linear_proved : trkV2Linear := by
  intro Ω _ Q A M U Z h
  exact ⟨trkV2_lintegral_abs_le h, trkV2_setLIntegral_Z_le h⟩

end VPFPChaos.Tracking.V2

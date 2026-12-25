module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFixed
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernelGain
public import RieszChaos.ProofsB.StrongProfile.SFDensityDiff

/-!
# Exponential density bounds and the density difference estimate

Explicit-constant version of `spExp_density_bound`, the slice integrability
of the transported non-Gaussian density, and the `L∞` difference bound
`spExp_density_diff_bound` for spatial marginals transported by two fields
with the same bounds.  These are the non-Gaussian counterparts of
`SFDensityDiff.sp_density_diff_bound` and `SFFieldMapBounds.sp_density_bound_y`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-! ## Explicit constants -/

/-- Exponential decay rate of the spatial marginal on `[0, τ]`. -/
noncomputable def spExpDensA : ℝ := 1 / (3 * Real.sqrt 2)

lemma spExpDensA_pos : 0 < spExpDensA := by
  unfold spExpDensA; positivity

/-- Velocity integral of the exponential majorant. -/
noncomputable def spExpDensV : ℝ := ∫ v : Pos, Real.exp (-(spExpDensA * ‖v‖))

lemma spExpDensV_nonneg : 0 ≤ spExpDensV :=
  integral_nonneg fun v => (Real.exp_pos _).le

/-- The explicit density constant. -/
noncomputable def spExpDensC : ℝ := (∫ w : Phase, spExpRaw w)⁻¹ * spExpDensV

lemma spExpDensC_nonneg : 0 ≤ spExpDensC :=
  mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le spExpDensV_nonneg

/-- Difference-bound decay rate (also used for the kernel bounds). -/
noncomputable def spExpDiffA : ℝ := 1 / (8 * Real.sqrt 2)

lemma spExpDiffA_pos : 0 < spExpDiffA := by
  unfold spExpDiffA; positivity

lemma spExpDiffA_le_densA : spExpDiffA ≤ spExpDensA := by
  unfold spExpDiffA spExpDensA
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.sqrt_nonneg 2]

noncomputable def spExpDiffV : ℝ := ∫ v : Pos, Real.exp (-(spExpDiffA * ‖v‖))

lemma spExpDiffV_nonneg : 0 ≤ spExpDiffV :=
  integral_nonneg fun v => (Real.exp_pos _).le

/-- Weighted Lipschitz constant of `spExpDatum`. -/
noncomputable def spExpDatumLipC : ℝ := Classical.choose spExpDatumSubLe

lemma spExpDatumLipC_spec : 0 ≤ spExpDatumLipC ∧ ∀ z a b : Phase,
    ‖a - z‖ ≤ ‖z‖ / 2 + 1 / 16 → ‖b - z‖ ≤ ‖z‖ / 2 + 1 / 16 →
    ‖spExpDatum a - spExpDatum b‖ ≤
      spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) * ‖a - b‖ :=
  Classical.choose_spec spExpDatumSubLe

/-- Constant in the spatial-density difference bound. -/
noncomputable def spExpDensDiffC : ℝ := spExpDatumLipC * spExpDiffV

lemma spExpDensDiffC_nonneg : 0 ≤ spExpDensDiffC :=
  mul_nonneg spExpDatumLipC_spec.1 spExpDiffV_nonneg

/-! ## Slice integrability and the explicit density bound -/

lemma spExp_slice_continuous {E : ℝ → Pos → Pos} {L : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    {t : ℝ} (y : Pos) :
    Continuous (fun v : Pos => spExpTransDens E t (y, v)) := by
  have hflow : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  have hcont_flow : Continuous (fun z : Phase => spFlow E 0 t z) := by
    have h := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hflow 0 t
    exact LipschitzWith.continuous (K := Real.toNNReal (Real.exp ((max 1 L) * |0 - t|)))
      (by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
        simpa [dist_eq_norm] using h x y)
  exact spExpDatum_contDiff.continuous.comp
    (hcont_flow.comp (continuous_const.prodMk continuous_id))

lemma spExp_slice_integrable {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (y : Pos) :
    Integrable (fun v : Pos => spExpTransDens E t (y, v)) volume := by
  have hcont := spExp_slice_continuous (E := E) hL0 hEc hLip (t := t) y
  have hpt : ∀ v : Pos,
      spExpTransDens E t (y, v) ≤
        (∫ w : Phase, spExpRaw w)⁻¹ *
          (Real.exp (-(spExpDensA * ‖y‖)) * Real.exp (-(spExpDensA * ‖v‖))) := by
    intro v
    have h := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht0 htτ (y, v)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
    have hjb : (‖y‖ + ‖v‖) / Real.sqrt 2 ≤ japaneseBracket (y, v) :=
      japaneseBracket_ge_sum (y, v)
    have hle : -(1 / 3 : ℝ) * japaneseBracket (y, v) ≤
        -(spExpDensA * ‖y‖) + -(spExpDensA * ‖v‖) := by
      have h1 : (1 / 3 : ℝ) * ((‖y‖ + ‖v‖) / Real.sqrt 2) ≤
          (1 / 3 : ℝ) * japaneseBracket (y, v) := by gcongr
      have h2 : (1 / 3 : ℝ) * ((‖y‖ + ‖v‖) / Real.sqrt 2) =
          spExpDensA * ‖y‖ + spExpDensA * ‖v‖ := by
        simp only [spExpDensA]; ring
      linarith
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hle
  have hint : Integrable (fun v : Pos =>
      ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(spExpDensA * ‖y‖))) *
        Real.exp (-(spExpDensA * ‖v‖))) volume :=
    (spExp_integrable_exp_neg_norm spExpDensA_pos).const_mul _
  refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have hnn : 0 ≤ spExpTransDens E t (y, v) := by
    unfold spExpTransDens spExpDatum
    exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
  rw [Real.norm_of_nonneg hnn]
  calc spExpTransDens E t (y, v)
      ≤ (∫ w : Phase, spExpRaw w)⁻¹ *
          (Real.exp (-(spExpDensA * ‖y‖)) * Real.exp (-(spExpDensA * ‖v‖))) := hpt v
    _ = ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(spExpDensA * ‖y‖))) *
          Real.exp (-(spExpDensA * ‖v‖)) := by ring

/-- Explicit-constant version of `spExp_density_bound`. -/
theorem spExp_density_boundC {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) :
    ∀ t' ∈ Set.Icc 0 τ, ∀ y : Pos,
      ‖spatialDensity (spExpTransDens E) t' y‖ ≤
        spExpDensC * Real.exp (-(spExpDensA * ‖y‖)) := by
  intro t' ht' y
  have hslice_cont : Continuous (fun v : Pos => spExpTransDens E t' (y, v)) :=
    spExp_slice_continuous (E := E) hL0 hEc hLip (t := t') y
  have hslice_int : Integrable (fun v : Pos => spExpTransDens E t' (y, v)) :=
    spExp_slice_integrable (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht'.1 ht'.2 y
  have hpt : ∀ v : Pos,
      spExpTransDens E t' (y, v) ≤
        (∫ w : Phase, spExpRaw w)⁻¹ *
          (Real.exp (-(spExpDensA * ‖y‖)) * Real.exp (-(spExpDensA * ‖v‖))) := by
    intro v
    have h := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht'.1 ht'.2 (y, v)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
    have hjb : (‖y‖ + ‖v‖) / Real.sqrt 2 ≤ japaneseBracket (y, v) :=
      japaneseBracket_ge_sum (y, v)
    have hle : -(1 / 3 : ℝ) * japaneseBracket (y, v) ≤
        -(spExpDensA * ‖y‖) + -(spExpDensA * ‖v‖) := by
      have h1 : (1 / 3 : ℝ) * ((‖y‖ + ‖v‖) / Real.sqrt 2) ≤
          (1 / 3 : ℝ) * japaneseBracket (y, v) := by gcongr
      have h2 : (1 / 3 : ℝ) * ((‖y‖ + ‖v‖) / Real.sqrt 2) =
          spExpDensA * ‖y‖ + spExpDensA * ‖v‖ := by
        simp only [spExpDensA]; ring
      linarith
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hle
  have hmajor : Integrable (fun v : Pos =>
      ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(spExpDensA * ‖y‖))) *
        Real.exp (-(spExpDensA * ‖v‖))) volume :=
    (spExp_integrable_exp_neg_norm spExpDensA_pos).const_mul _
  unfold spatialDensity
  calc ‖∫ v : Pos, spExpTransDens E t' (y, v)‖
      ≤ ∫ v : Pos, ‖spExpTransDens E t' (y, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(spExpDensA * ‖y‖))) *
          Real.exp (-(spExpDensA * ‖v‖)) := by
        refine integral_mono hslice_int.norm hmajor (fun v => ?_)
        have hnn : 0 ≤ spExpTransDens E t' (y, v) := by
          unfold spExpTransDens spExpDatum
          exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
        rw [Real.norm_of_nonneg hnn]
        calc spExpTransDens E t' (y, v)
            ≤ (∫ w : Phase, spExpRaw w)⁻¹ *
                (Real.exp (-(spExpDensA * ‖y‖)) * Real.exp (-(spExpDensA * ‖v‖))) := hpt v
          _ = ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(spExpDensA * ‖y‖))) *
                Real.exp (-(spExpDensA * ‖v‖)) := by ring
    _ = ((∫ w : Phase, spExpRaw w)⁻¹ * spExpDensV) * Real.exp (-(spExpDensA * ‖y‖)) := by
        rw [integral_const_mul]
        simp only [spExpDensV]
        ring
    _ = spExpDensC * Real.exp (-(spExpDensA * ‖y‖)) := rfl

/-! ## Difference bound for two transported spatial densities -/

/-- `L∞` difference bound for the spatial marginals transported by two Lipschitz
fields with the same bounds.  Non-Gaussian counterpart of
`SFDensityDiff.sp_density_diff_bound`. -/
lemma spExp_density_diff_bound {E1 E2 : ℝ → Pos → Pos} {M L τ D : ℝ}
    (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hEc1 : Continuous (fun p : ℝ × Pos => E1 p.1 p.2))
    (hEc2 : Continuous (fun p : ℝ × Pos => E2 p.1 p.2))
    (hLip1 : ∀ (t : ℝ) (x y : Pos), ‖E1 t x - E1 t y‖ ≤ L * ‖x - y‖)
    (hLip2 : ∀ (t : ℝ) (x y : Pos), ‖E2 t x - E2 t y‖ ≤ L * ‖x - y‖)
    (hM1 : ∀ (t : ℝ) (x : Pos), ‖E1 t x‖ ≤ M)
    (hM2 : ∀ (t : ℝ) (x : Pos), ‖E2 t x‖ ≤ M)
    (hD : ∀ (r : ℝ) (x : Pos), ‖E1 r x - E2 r x‖ ≤ D)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (y : Pos) :
    ‖spatialDensity (spExpTransDens E1) t y - spatialDensity (spExpTransDens E2) t y‖ ≤
      spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * t)) *
        Real.exp (-(spExpDiffA * ‖y‖)) := by
  have hφ1 : CoulombCutoff.IsTimeDepFlow (spVF E1) (spFlow E1) :=
    spFlow_isFlow (spFlow_exists hL0 hEc1 hLip1)
  have hφ2 : CoulombCutoff.IsTimeDepFlow (spVF E2) (spFlow E2) :=
    spFlow_isFlow (spFlow_exists hL0 hEc2 hLip2)
  have hslice1 := spExp_slice_integrable (E := E1) (M := M) (L := L) (τ := τ)
    hL0 hEc1 hLip1 hM1 hτ1 hMτ ht0 htτ y
  have hslice2 := spExp_slice_integrable (E := E2) (M := M) (L := L) (τ := τ)
    hL0 hEc2 hLip2 hM2 hτ1 hMτ ht0 htτ y
  have hdiff : spatialDensity (spExpTransDens E1) t y - spatialDensity (spExpTransDens E2) t y =
      ∫ v : Pos, (spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v)) := by
    unfold spatialDensity
    exact (integral_sub hslice1 hslice2).symm
  rw [hdiff]
  have hnorm_int : ‖∫ v : Pos, (spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v))‖ ≤
      ∫ v : Pos, ‖spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v)‖ :=
    norm_integral_le_integral_norm _
  have ht1 : t ≤ 1 := le_trans htτ (le_trans hτ1 (by norm_num))
  have hM10 : 0 ≤ M := (norm_nonneg _).trans (hM1 0 0)
  have hM20 : 0 ≤ M := (norm_nonneg _).trans (hM2 0 0)
  have hpoint : ∀ v : Pos,
      ‖spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v)‖ ≤
        (spExpDatumLipC * (Real.exp ((max 1 L) * τ) * (D * t))) *
          (Real.exp (-(spExpDiffA * ‖y‖)) * Real.exp (-(spExpDiffA * ‖v‖))) := by
    intro v
    let z : Phase := (y, v)
    let a : Phase := spFlow E1 0 t z
    let b : Phase := spFlow E2 0 t z
    have ha : ‖a - z‖ ≤ ‖z‖ / 2 + 1 / 16 := by
      have hdisp := sp_flow_backward_displacement hL0 hEc1 hLip1 hφ1 hM1 ht0 ht1 z
      have h1 : t * ‖z‖ ≤ (1 / 4) * ‖z‖ := by
        gcongr; exact le_trans htτ hτ1
      have h2 : 2 * M * t ≤ 1 / 16 := by
        have hMt : M * t ≤ M * τ := mul_le_mul_of_nonneg_left htτ hM10
        have h2 := hMτ
        nlinarith
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      linarith
    have hb : ‖b - z‖ ≤ ‖z‖ / 2 + 1 / 16 := by
      have hdisp := sp_flow_backward_displacement hL0 hEc2 hLip2 hφ2 hM2 ht0 ht1 z
      have h1 : t * ‖z‖ ≤ (1 / 4) * ‖z‖ := by
        gcongr; exact le_trans htτ hτ1
      have h2 : 2 * M * t ≤ 1 / 16 := by
        have hMt : M * t ≤ M * τ := mul_le_mul_of_nonneg_left htτ hM20
        have h2 := hMτ
        nlinarith
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      linarith
    have hsub : ‖spExpDatum a - spExpDatum b‖ ≤
        spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) * ‖a - b‖ :=
      spExpDatumLipC_spec.2 z a b ha hb
    have hflowdiff : ‖a - b‖ ≤ Real.exp ((max 1 L) * τ) * (D * t) :=
      sp_flow_diff_bound hL0 hD0 hEc1 hEc2 hLip1 hLip2 hφ1 hφ2 hD ht0 htτ z
    have hjb : (‖y‖ + ‖v‖) / Real.sqrt 2 ≤ japaneseBracket z :=
      japaneseBracket_ge_sum z
    have hexp : Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) ≤
        Real.exp (-(spExpDiffA * ‖y‖)) * Real.exp (-(spExpDiffA * ‖v‖)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (1 / 8 : ℝ) * ((‖y‖ + ‖v‖) / Real.sqrt 2) ≤
          (1 / 8 : ℝ) * japaneseBracket z := by gcongr
      have h2 : (1 / 8 : ℝ) * ((‖y‖ + ‖v‖) / Real.sqrt 2) =
          spExpDiffA * ‖y‖ + spExpDiffA * ‖v‖ := by
        simp only [spExpDiffA]; ring
      linarith
    have hC0 : 0 ≤ spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) :=
      mul_nonneg spExpDatumLipC_spec.1 (Real.exp_pos _).le
    have hstep1 : ‖spExpDatum a - spExpDatum b‖ ≤
        (spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z)) *
          (Real.exp ((max 1 L) * τ) * (D * t)) := by
      calc ‖spExpDatum a - spExpDatum b‖
          ≤ spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) * ‖a - b‖ := hsub
        _ ≤ (spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z)) *
              (Real.exp ((max 1 L) * τ) * (D * t)) :=
            mul_le_mul_of_nonneg_left hflowdiff hC0
    have h2 : ‖spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v)‖ =
        ‖spExpDatum a - spExpDatum b‖ := rfl
    rw [h2]
    calc ‖spExpDatum a - spExpDatum b‖
        ≤ (spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z)) *
            (Real.exp ((max 1 L) * τ) * (D * t)) := hstep1
      _ ≤ (spExpDatumLipC * (Real.exp ((max 1 L) * τ) * (D * t))) *
            (Real.exp (-(spExpDiffA * ‖y‖)) * Real.exp (-(spExpDiffA * ‖v‖))) := by
          have hcoef : 0 ≤ spExpDatumLipC * (Real.exp ((max 1 L) * τ) * (D * t)) := by
            have hD0' : 0 ≤ D * t := mul_nonneg hD0 ht0
            exact mul_nonneg spExpDatumLipC_spec.1 (mul_nonneg (Real.exp_pos _).le hD0')
          have hEq : (spExpDatumLipC * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z)) *
              (Real.exp ((max 1 L) * τ) * (D * t)) =
              (spExpDatumLipC * (Real.exp ((max 1 L) * τ) * (D * t))) *
                Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) := by ring
          rw [hEq]
          exact mul_le_mul_of_nonneg_left hexp hcoef
  let Cpre : ℝ := spExpDatumLipC * (Real.exp ((max 1 L) * τ) * (D * t)) *
      Real.exp (-(spExpDiffA * ‖y‖))
  have hCpre0 : 0 ≤ Cpre := by
    have hD0' : 0 ≤ D * t := mul_nonneg hD0 ht0
    have h1 : 0 ≤ spExpDatumLipC * (Real.exp ((max 1 L) * τ) * (D * t)) :=
      mul_nonneg spExpDatumLipC_spec.1 (mul_nonneg (Real.exp_pos _).le hD0')
    exact mul_nonneg h1 (Real.exp_pos _).le
  have hmajor : Integrable (fun v : Pos => Cpre * Real.exp (-(spExpDiffA * ‖v‖))) volume :=
    (spExp_integrable_exp_neg_norm spExpDiffA_pos).const_mul Cpre
  have hmono : (∫ v : Pos, ‖spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v)‖) ≤
      ∫ v : Pos, Cpre * Real.exp (-(spExpDiffA * ‖v‖)) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
      hmajor (Filter.Eventually.of_forall fun v => ?_)
    have h := hpoint v
    calc ‖spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v)‖
        ≤ (spExpDatumLipC * (Real.exp ((max 1 L) * τ) * (D * t))) *
            (Real.exp (-(spExpDiffA * ‖y‖)) * Real.exp (-(spExpDiffA * ‖v‖))) := h
      _ = Cpre * Real.exp (-(spExpDiffA * ‖v‖)) := by simp only [Cpre]; ring
  have hint_eq : (∫ v : Pos, Cpre * Real.exp (-(spExpDiffA * ‖v‖))) = Cpre * spExpDiffV := by
    rw [integral_const_mul]; rfl
  calc ‖∫ v : Pos, (spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v))‖
      ≤ ∫ v : Pos, ‖spExpTransDens E1 t (y, v) - spExpTransDens E2 t (y, v)‖ := hnorm_int
    _ ≤ ∫ v : Pos, Cpre * Real.exp (-(spExpDiffA * ‖v‖)) := hmono
    _ = Cpre * spExpDiffV := hint_eq
    _ = spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * t)) *
          Real.exp (-(spExpDiffA * ‖y‖)) := by
        simp only [Cpre, spExpDensDiffC]; ring

end RieszChaos.I1

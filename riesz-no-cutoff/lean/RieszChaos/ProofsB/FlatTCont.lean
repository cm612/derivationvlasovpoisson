module

public import RieszChaos.ProofsB.FlatFarContinuity

/-!
# Norm continuity of the flat pulled-back operator family
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- Near-kernel weighted bounds with a single NNReal Schur constant when the
tail mass is finite. -/
lemma flat_near_weighted_nn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (htop : pr_tailN α R ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Cn : NNReal, (Cn : ℝ) = C ∧
      ∀ t ∈ profileTimeInterval T,
        (∀ z : Phase,
          ∫⁻ z' : Phase,
            ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
              ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
            (Cn : ENNReal) * ENNReal.ofReal (flatWeight f 0 z)) ∧
        (∀ z' : Phase,
          ∫⁻ z : Phase,
            ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
              ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
            (Cn : ENNReal) * ENNReal.ofReal (flatWeight f 0 z')) := by
  obtain ⟨C, hC0, hCbound⟩ := flat_near_weighted_schur_bound h hα D hχ
  have htail0 : 0 ≤ (pr_tailN α R).toReal := ENNReal.toReal_nonneg
  let C' : ℝ := C * (pr_tailN α R).toReal
  have hC'0 : 0 ≤ C' := mul_nonneg hC0 htail0
  refine ⟨C', hC'0, Real.toNNReal C', Real.coe_toNNReal C' hC'0, fun t ht => ?_⟩
  have hrew : ENNReal.ofReal C * pr_tailN α R = ENNReal.ofReal C' := by
    dsimp [C']
    rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_toReal htop]
  have hcoe : ENNReal.ofReal C' = ((Real.toNNReal C' : NNReal) : ENNReal) :=
    (ENNReal.ofNNReal_toNNReal C').symm
  constructor
  · intro z
    have h1 := (hCbound R hR t ht).1 z
    calc ∫⁻ z' : Phase,
          ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z) := h1
      _ = ENNReal.ofReal C' * ENNReal.ofReal (flatWeight f 0 z) := by rw [hrew]
      _ = ((Real.toNNReal C' : NNReal) : ENNReal) * ENNReal.ofReal (flatWeight f 0 z) := by
          rw [hcoe]
  · intro z'
    have h1 := (hCbound R hR t ht).2 z'
    calc ∫⁻ z : Phase,
          ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z') := h1
      _ = ENNReal.ofReal C' * ENNReal.ofReal (flatWeight f 0 z') := by rw [hrew]
      _ = ((Real.toNNReal C' : NNReal) : ENNReal) * ENNReal.ofReal (flatWeight f 0 z') := by
          rw [hcoe]

/-- Uniform norm bound for the difference of a pulled-back representative and
a far representative, proportional to the tail mass `pr_tailN`. -/
theorem flat_nearOp_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (htop : pr_tailN α R ≠ ⊤)
    {Tpull Tfar : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hPull : ∀ t ∈ profileTimeInterval T,
      RepresentsIntegralOperator (pulledBackKernel α f D.Φ t) (Tpull t))
    (hFar : ∀ t ∈ profileTimeInterval T,
      RepresentsIntegralOperator (pr_farK α f D.Φ χ R t) (Tfar t))
    (C : ℝ) (hC0 : 0 ≤ C) (hnear : ∀ (R' : ℝ), 0 < R' → ∀ t ∈ profileTimeInterval T,
      (∀ z : Phase,
        ∫⁻ z' : Phase,
          ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R' t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal C * pr_tailN α R' * ENNReal.ofReal (flatWeight f 0 z)) ∧
      (∀ z' : Phase,
        ∫⁻ z : Phase,
          ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R' t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal C * pr_tailN α R' * ENNReal.ofReal (flatWeight f 0 z'))) :
    ∀ t ∈ profileTimeInterval T,
      ‖Tpull t - Tfar t‖ ≤ C * (pr_tailN α R).toReal := by
  let Cn : NNReal := ⟨C * (pr_tailN α R).toReal,
    mul_nonneg hC0 ENNReal.toReal_nonneg⟩
  have hCnreal : (Cn : ℝ) = C * (pr_tailN α R).toReal := rfl
  have hrewC : ENNReal.ofReal C * pr_tailN α R =
      ENNReal.ofReal (C * (pr_tailN α R).toReal) := by
    rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_toReal htop]
  have hcoeC : ENNReal.ofReal (C * (pr_tailN α R).toReal) = (Cn : ENNReal) := by
    rw [← hCnreal]
    exact (ENNReal.coe_nnreal_eq Cn).symm
  obtain ⟨CrP, CcP, hschP⟩ := flat_pulled_weighted_schur_uniform h hα D
  obtain ⟨CrF, CcF, hschF⟩ := flat_far_weighted_schur_uniform h hα D hχ hR
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hwpos : ∀ z : Phase, 0 < flatWeight f 0 z :=
    fun z => flatWeight_pos f 0 z (h.nonnegative 0 hh z)
  have hwmeas : Measurable (flatWeight f 0) :=
    flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
  intro t ht
  have hmeasPull := flat_pulledBackKernel_measurable h hα D ht
  have hmeasFar := flat_pr_farK_measurable h hα D hχ hR ht
  have hIntP : ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      ∀ᵐ x ∂(vlasovMeasure f 0),
        Integrable (fun y : Phase => pulledBackKernel α f D.Φ t x y * (g : Phase → ℝ) y)
          (vlasovMeasure f 0) := by
    intro g
    exact ws_integrable_ae (μ := vlasovMeasure f 0)
      (K := pulledBackKernel α f D.Φ t) (w := flatWeight f 0)
      hmeasPull hwpos hwmeas
      (Filter.Eventually.of_forall fun z => (hschP t ht).1 z)
      (Filter.Eventually.of_forall fun z' => (hschP t ht).2 z') g
  have hIntF : ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      ∀ᵐ x ∂(vlasovMeasure f 0),
        Integrable (fun y : Phase => pr_farK α f D.Φ χ R t x y * (g : Phase → ℝ) y)
          (vlasovMeasure f 0) := by
    intro g
    exact ws_integrable_ae (μ := vlasovMeasure f 0)
      (K := pr_farK α f D.Φ χ R t) (w := flatWeight f 0)
      hmeasFar hwpos hwmeas
      (Filter.Eventually.of_forall fun z => (hschF t ht).1 z)
      (Filter.Eventually.of_forall fun z' => (hschF t ht).2 z') g
  have hsub := pr_represent_sub (hPull t ht) (hFar t ht) hIntP hIntF
  have hKm : Measurable (Function.uncurry (fun x y : Phase =>
      pulledBackKernel α f D.Φ t x y - pr_farK α f D.Φ χ R t x y)) := by
    have hsubm := hmeasPull.sub hmeasFar
    convert hsubm using 2
    ext p
    simp [Function.uncurry, Pi.sub_apply]
  have hbound := ws_norm_of_rep (μ := vlasovMeasure f 0)
    (K := fun x y : Phase => pulledBackKernel α f D.Φ t x y - pr_farK α f D.Φ χ R t x y)
    (w := flatWeight f 0) (T := Tpull t - Tfar t) hsub hKm hwpos hwmeas
    (Cr := Cn) (Cc := Cn)
    (Filter.Eventually.of_forall fun z =>
      by
        have h1 := (hnear R hR t ht).1 z
        calc ∫⁻ z' : Phase,
              ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
                ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0)
            ≤ ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z) := h1
          _ = ENNReal.ofReal (C * (pr_tailN α R).toReal) *
                ENNReal.ofReal (flatWeight f 0 z) := by rw [hrewC]
          _ = (Cn : ENNReal) * ENNReal.ofReal (flatWeight f 0 z) := by rw [hcoeC])
    (Filter.Eventually.of_forall fun z' =>
      by
        have h1 := (hnear R hR t ht).2 z'
        calc ∫⁻ z : Phase,
              ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
                ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0)
            ≤ ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z') := h1
          _ = ENNReal.ofReal (C * (pr_tailN α R).toReal) *
                ENNReal.ofReal (flatWeight f 0 z') := by rw [hrewC]
          _ = (Cn : ENNReal) * ENNReal.ofReal (flatWeight f 0 z') := by rw [hcoeC])
  have hCn0 : 0 ≤ (Cn : ℝ) := NNReal.coe_nonneg Cn
  have heq : Real.sqrt ((Cn : ℝ) * Cn) = C * (pr_tailN α R).toReal := by
    rw [← hCnreal, ← sq, Real.sqrt_sq hCn0]
  exact hbound.trans (le_of_eq heq)

/-- Norm continuity of any representative family of the flat pulled-back kernel
on `[0,T+1]`. -/
theorem flat_pulledBackOp_tendsto_norm {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f)
    {Tpull : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hPull : RepresentsPulledBackKernelsOn α f D.Φ (profileTimeInterval T) Tpull)
    {t0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T) :
    Tendsto Tpull (𝓝[profileTimeInterval T] t0) (𝓝 (Tpull t0)) := by
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  obtain ⟨χ, hχ⟩ := pr_cutoff_exists
  obtain ⟨Cnear, hCnear0, hNear⟩ := flat_near_weighted_schur_bound h hα D hχ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have htail_lim : Tendsto (fun R : ℝ => pr_tailN α R) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    pr_tail_tendsto hα
  have htail_real : Tendsto (fun R : ℝ => (pr_tailN α R).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail_lim
    simpa [Function.comp_def] using h
  let δ : ℝ := (ε / 3) / (Cnear + 1)
  have hδpos : 0 < δ := by positivity
  have hev1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), (pr_tailN α R).toReal < δ :=
    htail_real.eventually (Iio_mem_nhds hδpos)
  have hev2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), pr_tailN α R < 1 :=
    htail_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ENNReal) < 1))
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R ∧ pr_tailN α R ≠ ⊤ ∧
      Cnear * (pr_tailN α R).toReal < ε / 3 := by
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with R hR hR1 hR2
    refine ⟨hR, ne_of_lt (lt_of_lt_of_le hR2 (le_top : (1 : ENNReal) ≤ ⊤)), ?_⟩
    have htail0 : 0 ≤ (pr_tailN α R).toReal := ENNReal.toReal_nonneg
    have hden : 0 < Cnear + 1 := by linarith
    have hmul : (Cnear + 1) * (pr_tailN α R).toReal < (Cnear + 1) * δ :=
      mul_lt_mul_of_pos_left hR1 hden
    have hcalc : (Cnear + 1) * δ = ε / 3 := by
      dsimp [δ]
      field_simp [ne_of_gt hden]
    have hle : Cnear * (pr_tailN α R).toReal ≤
        (Cnear + 1) * (pr_tailN α R).toReal := by
      nlinarith [htail0]
    linarith
  obtain ⟨R, hRpos, hRtop, hRsmall⟩ := hev.exists
  obtain ⟨Tfar, hTfar, Crf, Ccf, hfarSchur⟩ :=
    exists_flat_farOperator h hα D hχ hRpos
  have hfarCont : Tendsto Tfar (𝓝[profileTimeInterval T] t0) (𝓝 (Tfar t0)) :=
    flat_farOp_tendsto_norm h hα D hχ hRpos hTfar ht0
  have hfar_metric : ∀ᶠ s in 𝓝[profileTimeInterval T] t0,
      dist (Tfar s) (Tfar t0) < ε / 3 :=
    (Metric.tendsto_nhds.mp hfarCont) (ε / 3) hε3
  filter_upwards [hfar_metric, self_mem_nhdsWithin] with s hs_dist hsI
  have hnear_s := flat_nearOp_norm_le h hα D hχ hRpos hRtop hPull hTfar
    Cnear hCnear0 hNear s hsI
  have hnear_t0 := flat_nearOp_norm_le h hα D hχ hRpos hRtop hPull hTfar
    Cnear hCnear0 hNear t0 ht0
  have hn1 : ‖Tpull s - Tfar s‖ < ε / 3 := lt_of_le_of_lt hnear_s hRsmall
  have hn2 : ‖Tfar t0 - Tpull t0‖ < ε / 3 := by
    have h1 := hnear_t0
    rw [norm_sub_rev] at h1
    exact lt_of_le_of_lt h1 hRsmall
  have hf3 : ‖Tfar s - Tfar t0‖ < ε / 3 := by
    rwa [dist_eq_norm] at hs_dist
  rw [dist_eq_norm]
  have heq : Tpull s - Tpull t0 =
      (Tpull s - Tfar s) + (Tfar s - Tfar t0) + (Tfar t0 - Tpull t0) := by
    abel
  rw [heq]
  have htri : ‖(Tpull s - Tfar s) + (Tfar s - Tfar t0) + (Tfar t0 - Tpull t0)‖ ≤
      ‖Tpull s - Tfar s‖ + ‖Tfar s - Tfar t0‖ + ‖Tfar t0 - Tpull t0‖ := by
    have h1 := norm_add_le ((Tpull s - Tfar s) + (Tfar s - Tfar t0)) (Tfar t0 - Tpull t0)
    have h2 := norm_add_le (Tpull s - Tfar s) (Tfar s - Tfar t0)
    linarith
  linarith

end RieszChaos.FlatM4

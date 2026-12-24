module

public import RieszChaos.ProofsB.FlatNear

/-!
# Time continuity of the regularised far operator on a flat profile
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- At a non-zero density point the velocity score is the vector
`f_t⁻¹ ∇_v f_t`. -/
lemma flat_score_velocity_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase)
    (hz : f t z ≠ 0) :
    velocityScore f t z = (f t z)⁻¹ •
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  apply ext_inner_right ℝ
  intro w
  have hinner := flat_score_inner h ht z w
  have hcand : ⟪(f t z)⁻¹ •
        (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)), w⟫_ℝ =
      (f t z)⁻¹ * fderiv ℝ (f t) z (0, w) := by
    rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
    simp
  rw [hcand, ← hinner]
  field_simp [hz]

/-- Continuity in time of the velocity score along a flat characteristic. -/
theorem flat_score_along_flow_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) (z : Phase) :
    ContinuousOn (fun s : ℝ => velocityScore f s (D.Φ s 0 z)) (profileTimeInterval T) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  by_cases hz0 : f 0 z = 0
  · have hconst : Set.EqOn (fun _ : ℝ => (0 : Pos))
        (fun s : ℝ => velocityScore f s (D.Φ s 0 z)) (profileTimeInterval T) := by
      intro s hs
      have hdens := D.density_forward s hs z
      exact (velocityScore_of_zero f s (D.Φ s 0 z) (by rw [hdens]; exact hz0)).symm
    exact continuousOn_const.congr hconst.symm
  · have hpos0 : 0 < f 0 z :=
      lt_of_le_of_ne (h.nonnegative 0 h0 z) (Ne.symm hz0)
    have hne : ∀ s ∈ profileTimeInterval T, f s (D.Φ s 0 z) ≠ 0 := by
      intro s hs
      rw [D.density_forward s hs z]
      exact hz0
    have hflow : ContinuousOn (fun s : ℝ => D.Φ s 0 z) (profileTimeInterval T) :=
      pr_flow_time_continuousOn D.frame z
    have hval : ContinuousOn (fun s : ℝ => f s (D.Φ s 0 z)) (profileTimeInterval T) :=
      h.classical.contDiffOn.continuousOn.comp
        (continuousOn_id.prodMk hflow)
        (fun s hs => ⟨hs, mem_univ _⟩)
    have hfd : ContinuousOn
        (fun s : ℝ => fderiv ℝ (f s) (D.Φ s 0 z)) (profileTimeInterval T) :=
      (continuousOn_fderiv_slice h.classical h.hT).comp
        (continuousOn_id.prodMk hflow)
        (fun s hs => ⟨hs, mem_univ _⟩)
    have hDcomp : ContinuousOn
        (fun s : ℝ => (fderiv ℝ (f s) (D.Φ s 0 z)).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) (profileTimeInterval T) :=
      hfd.clm_comp continuousOn_const
    have hDual : ContinuousOn
        (fun s : ℝ => (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (f s) (D.Φ s 0 z)).comp
            (ContinuousLinearMap.inr ℝ Pos Pos))) (profileTimeInterval T) :=
      (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hDcomp
    have hsmul : ContinuousOn
        (fun s : ℝ => (f s (D.Φ s 0 z))⁻¹ •
          (InnerProductSpace.toDual ℝ Pos).symm
            ((fderiv ℝ (f s) (D.Φ s 0 z)).comp
              (ContinuousLinearMap.inr ℝ Pos Pos))) (profileTimeInterval T) :=
      (hval.inv₀ hne).smul hDual
    refine hsmul.congr ?_
    intro s hs
    exact flat_score_velocity_eq h hs (D.Φ s 0 z) (hne s hs)

/-- Time continuity of the regularised far kernel at a fixed pair of frame
points. -/
theorem flat_farK_continuousOn_time {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (z z' : Phase) :
    ContinuousOn (fun t : ℝ => pr_farK α f D.Φ χ R t z z') (profileTimeInterval T) := by
  have hψ := flat_score_along_flow_continuousOn h hα D z
  have hflowz : ContinuousOn (fun t : ℝ => D.Φ t 0 z) (profileTimeInterval T) :=
    pr_flow_time_continuousOn D.frame z
  have hflowz' : ContinuousOn (fun t : ℝ => D.Φ t 0 z') (profileTimeInterval T) :=
    pr_flow_time_continuousOn D.frame z'
  have hposz : ContinuousOn (fun t : ℝ => (D.Φ t 0 z).1) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn hflowz
  have hposz' : ContinuousOn (fun t : ℝ => (D.Φ t 0 z').1) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn hflowz'
  have hKR : ContinuousOn
      (fun t : ℝ => regularisedKernel α χ R ((D.Φ t 0 z).1 - (D.Φ t 0 z').1))
      (profileTimeInterval T) :=
    (pr_regKernel_continuous hα hχ hR).continuousOn.comp (hposz.sub hposz')
      (fun t ht => mem_univ _)
  have hE : ContinuousOn (fun t : ℝ => rieszField α f t (D.Φ t 0 z).1)
      (profileTimeInterval T) :=
    (rieszField_continuousOn hα h).comp
      (continuousOn_id.prodMk hposz) (fun t ht => ⟨ht, mem_univ _⟩)
  unfold pr_farK
  exact hψ.inner (hKR.sub hE)

/-- Uniform weighted score bound along the characteristic. -/
lemma flat_score_flow_weight_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) :
    ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore f t (D.Φ t 0 z)‖ ≤ Cψ * flatWeight f 0 z := by
  obtain ⟨Cψ, hCψ0, hCψb⟩ := flat_score_bound h hα D
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  refine ⟨Cψ, hCψ0, fun t ht z => ?_⟩
  have hb := hCψb t ht (D.Φ t 0 z)
  have hdens : f t (D.Φ t 0 z) = f 0 z := D.density_forward t ht z
  rw [hdens] at hb
  by_cases hz : f 0 z = 0
  · have h0 : ‖velocityScore f t (D.Φ t 0 z)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      have hb0 : ‖velocityScore f t (D.Φ t 0 z)‖ ≤ Cψ * (0 : ℝ) ^ (-(1 / 4 : ℝ)) := by
        simpa [hz] using hb
      simpa [Real.zero_rpow (by norm_num : (-(1 / 4 : ℝ)) ≠ 0)] using hb0
    rw [h0]
    exact mul_nonneg hCψ0 (le_of_lt (flatWeight_pos f 0 z (h.nonnegative 0 hh z)))
  · have hw : flatWeight f 0 z = (f 0 z) ^ (-(1 / 4 : ℝ)) := by
      simp [flatWeight, hz]
    rw [hw]
    exact hb

/-- `∫ flatWeight_0² dμ_0` is finite. -/
lemma flat_weight_sq_mu_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫⁻ z : Phase, ENNReal.ofReal ((flatWeight f 0 z) ^ 2) ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal C := by
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  obtain ⟨Cint, hCint, hCintb⟩ := flat_value_rpow_integrable h (p := 1 / 2) (by norm_num)
  refine ⟨Cint, hCint, ?_⟩
  have hmeasG : Measurable (fun z : Phase => ENNReal.ofReal ((flatWeight f 0 z) ^ 2)) := by
    exact ENNReal.measurable_ofReal.comp
      ((flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous).pow_const 2)
  have hconv : ∫⁻ z : Phase, ENNReal.ofReal ((flatWeight f 0 z) ^ 2)
      ∂(vlasovMeasure f 0) =
      ∫⁻ z : Phase, ENNReal.ofReal (f 0 z) *
        ENNReal.ofReal ((flatWeight f 0 z) ^ 2) ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    exact lintegral_withDensity_eq_lintegral_mul _ (flat_density_measurable h hh) hmeasG
  rw [hconv]
  have hpoint : ∀ z : Phase, ENNReal.ofReal (f 0 z) *
      ENNReal.ofReal ((flatWeight f 0 z) ^ 2) =
      ENNReal.ofReal ((f 0 z) ^ (1 / 2 : ℝ)) := by
    intro z
    have hnn := h.nonnegative 0 hh z
    by_cases hz : f 0 z = 0
    · have hw : flatWeight f 0 z = 1 := by simp [flatWeight, hz]
      rw [hz, hw, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      simp
    · have hpos : 0 < f 0 z := lt_of_le_of_ne hnn (Ne.symm hz)
      have hw : flatWeight f 0 z = (f 0 z) ^ (-(1 / 4 : ℝ)) := by
        simp [flatWeight, hz]
      have hWsq : ((f 0 z) ^ (-(1 / 4 : ℝ))) ^ 2 = (f 0 z) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast ((f 0 z) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hpos.le]
        congr 1
        norm_num
      have hmul : f 0 z * (f 0 z) ^ (-(1 / 2 : ℝ)) = (f 0 z) ^ (1 / 2 : ℝ) := by
        calc f 0 z * (f 0 z) ^ (-(1 / 2 : ℝ))
            = (f 0 z) ^ (1 : ℝ) * (f 0 z) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (f 0 z) ^ (1 + -(1 / 2 : ℝ)) := by rw [← Real.rpow_add hpos]
          _ = (f 0 z) ^ (1 / 2 : ℝ) := by congr 1; norm_num
      rw [← ENNReal.ofReal_mul hnn]
      congr 1
      rw [hw, hWsq, hmul]
  rw [lintegral_congr hpoint]
  have hint := hCintb 0 hh
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (h.nonnegative 0 hh z) _)]
  exact ENNReal.ofReal_le_ofReal hint.2

/-- Pointwise bound of the regularised far kernel by `MR * flatWeight_0(z)`. -/
lemma flat_farK_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ∃ MR : ℝ, 0 ≤ MR ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖pr_farK α f D.Φ χ R t z z'‖ ≤ MR * flatWeight f 0 z := by
  obtain ⟨Cψ, hCψ0, hCψb⟩ := flat_score_flow_weight_bound h hα D
  obtain ⟨CE, hCE0, hCEb⟩ := flat_field_bounded h hα
  let MR : ℝ := Cψ * (R ^ (-α) + CE)
  have hMR0 : 0 ≤ MR := mul_nonneg hCψ0 (add_nonneg (Real.rpow_nonneg hR.le (-α)) hCE0)
  refine ⟨MR, hMR0, fun t ht z z' => ?_⟩
  unfold pr_farK
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hforce : ‖regularisedKernel α χ R ((D.Φ t 0 z).1 - (D.Φ t 0 z').1) -
      rieszField α f t (D.Φ t 0 z).1‖ ≤ R ^ (-α) + CE :=
    (norm_sub_le _ _).trans
      (add_le_add (pr_regKernel_bound hα hχ hR _) (hCEb t ht (D.Φ t 0 z).1))
  have h1 := mul_le_mul_of_nonneg_left hforce (norm_nonneg (velocityScore f t (D.Φ t 0 z)))
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_right (hCψb t ht z)
    (add_nonneg (Real.rpow_nonneg hR.le (-α)) hCE0)
  calc ‖velocityScore f t (D.Φ t 0 z)‖ * (R ^ (-α) + CE)
      ≤ (Cψ * flatWeight f 0 z) * (R ^ (-α) + CE) := h2
    _ = MR * flatWeight f 0 z := by dsimp [MR]; ring

/-- Uniform upper bound on the `HS` mass of far-kernel differences. -/
lemma flat_farL_upper {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      pr_farL (α := α) f D.Φ χ R s t0 ≤ ENNReal.ofReal C := by
  obtain ⟨MR, hMR0, hMRb⟩ := flat_farK_bound h hα D hχ hR
  obtain ⟨Cw2, hCw20, hCw2b⟩ := flat_weight_sq_mu_bound h
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    h.isProbabilityMeasure_vlasovMeasure_zero
  let B : Phase → ENNReal := fun z =>
    ENNReal.ofReal ((2 * MR) ^ 2) * (ENNReal.ofReal (flatWeight f 0 z)) ^ 2
  have hBfin : ∀ z : Phase, B z ≠ ⊤ := by
    intro z
    dsimp [B]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hBint : ∫⁻ z : Phase, B z ∂(vlasovMeasure f 0) ≤
      ENNReal.ofReal ((2 * MR) ^ 2 * Cw2) := by
    have hBrew : ∫⁻ z : Phase, B z ∂(vlasovMeasure f 0) =
        ENNReal.ofReal ((2 * MR) ^ 2) *
          ∫⁻ z : Phase, ENNReal.ofReal ((flatWeight f 0 z) ^ 2)
            ∂(vlasovMeasure f 0) := by
      dsimp [B]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      refine lintegral_congr fun z => ?_
      have hpos : 0 ≤ flatWeight f 0 z :=
        le_of_lt (flatWeight_pos f 0 z (h.nonnegative 0 hh z))
      exact (ENNReal.ofReal_pow hpos 2).symm
    rw [hBrew]
    calc ENNReal.ofReal ((2 * MR) ^ 2) *
          ∫⁻ z : Phase, ENNReal.ofReal ((flatWeight f 0 z) ^ 2)
            ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal ((2 * MR) ^ 2) * ENNReal.ofReal Cw2 :=
          mul_le_mul_of_nonneg_left hCw2b bot_le
      _ = ENNReal.ofReal ((2 * MR) ^ 2 * Cw2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ⟨(2 * MR) ^ 2 * Cw2, mul_nonneg (sq_nonneg _) hCw20, fun s hs => ?_⟩
  have hpt : ∀ z z' : Phase,
      ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ₑ ^ 2 ≤ B z := by
    intro z z'
    have h1 := hMRb s hs z z'
    have h2 := hMRb t0 ht0 z z'
    have hdiff : ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ ≤
        2 * MR * flatWeight f 0 z := by
      calc ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖
          ≤ ‖pr_farK α f D.Φ χ R s z z'‖ + ‖pr_farK α f D.Φ χ R t0 z z'‖ :=
            norm_sub_le _ _
        _ ≤ MR * flatWeight f 0 z + MR * flatWeight f 0 z := add_le_add h1 h2
        _ = 2 * MR * flatWeight f 0 z := by ring
    have hW0 : 0 ≤ flatWeight f 0 z :=
      le_of_lt (flatWeight_pos f 0 z (h.nonnegative 0 hh z))
    have hsq : ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ ^ 2 ≤
        (2 * MR * flatWeight f 0 z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    calc ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ₑ ^ 2
        ≤ ENNReal.ofReal ((2 * MR * flatWeight f 0 z) ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs]
          have h1 : (ENNReal.ofReal |pr_farK α f D.Φ χ R s z z' -
              pr_farK α f D.Φ χ R t0 z z'|) ^ 2 =
              ENNReal.ofReal (|pr_farK α f D.Φ χ R s z z' -
                pr_farK α f D.Φ χ R t0 z z'| ^ 2) :=
            (ENNReal.ofReal_pow (abs_nonneg _) 2).symm
          rw [h1]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [Real.norm_eq_abs] using hsq
      _ = B z := by
          dsimp [B]
          rw [mul_pow, ← ENNReal.ofReal_pow hW0 2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  unfold pr_farL
  have hinner : ∀ z : Phase,
      ∫⁻ z' : Phase, ‖pr_farK α f D.Φ χ R s z z' -
          pr_farK α f D.Φ χ R t0 z z'‖ₑ ^ 2 ∂(vlasovMeasure f 0) ≤ B z := by
    intro z
    calc ∫⁻ z' : Phase, ‖pr_farK α f D.Φ χ R s z z' -
          pr_farK α f D.Φ χ R t0 z z'‖ₑ ^ 2 ∂(vlasovMeasure f 0)
        ≤ ∫⁻ _z' : Phase, B z ∂(vlasovMeasure f 0) := lintegral_mono fun z' => hpt z z'
      _ = B z := by rw [lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono hinner).trans ?_
  calc ∫⁻ z : Phase, B z ∂(vlasovMeasure f 0)
      ≤ ENNReal.ofReal ((2 * MR) ^ 2 * Cw2) := hBint

/-- Dominated-convergence proof of `HS` continuity of the regularised far
kernel. -/
theorem flat_farL_tendsto {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T) :
    Tendsto (fun s : ℝ => pr_farL (α := α) f D.Φ χ R s t0)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
  obtain ⟨MR, hMR0, hMRb⟩ := flat_farK_bound h hα D hχ hR
  obtain ⟨Cw2, hCw20, hCw2b⟩ := flat_weight_sq_mu_bound h
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    h.isProbabilityMeasure_vlasovMeasure_zero
  let B : Phase → ENNReal := fun z =>
    ENNReal.ofReal ((2 * MR) ^ 2) * (ENNReal.ofReal (flatWeight f 0 z)) ^ 2
  have hBfin : ∀ z : Phase, B z ≠ ⊤ := by
    intro z
    dsimp [B]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hBint : ∫⁻ z : Phase, B z ∂(vlasovMeasure f 0) ≤
      ENNReal.ofReal ((2 * MR) ^ 2 * Cw2) := by
    have hBrew : ∫⁻ z : Phase, B z ∂(vlasovMeasure f 0) =
        ENNReal.ofReal ((2 * MR) ^ 2) *
          ∫⁻ z : Phase, ENNReal.ofReal ((flatWeight f 0 z) ^ 2)
            ∂(vlasovMeasure f 0) := by
      dsimp [B]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      refine lintegral_congr fun z => ?_
      have hpos : 0 ≤ flatWeight f 0 z :=
        le_of_lt (flatWeight_pos f 0 z (h.nonnegative 0 hh z))
      exact (ENNReal.ofReal_pow hpos 2).symm
    rw [hBrew]
    calc ENNReal.ofReal ((2 * MR) ^ 2) *
          ∫⁻ z : Phase, ENNReal.ofReal ((flatWeight f 0 z) ^ 2)
            ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal ((2 * MR) ^ 2) * ENNReal.ofReal Cw2 :=
          mul_le_mul_of_nonneg_left hCw2b bot_le
      _ = ENNReal.ofReal ((2 * MR) ^ 2 * Cw2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  have hBint_ne : ∫⁻ z : Phase, B z ∂(vlasovMeasure f 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBint
  have hBbound : ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ₑ ^ 2 ≤ B z := by
    intro s hs z z'
    have h1 := hMRb s hs z z'
    have h2 := hMRb t0 ht0 z z'
    have hdiff : ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ ≤
        2 * MR * flatWeight f 0 z := by
      calc ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖
          ≤ ‖pr_farK α f D.Φ χ R s z z'‖ + ‖pr_farK α f D.Φ χ R t0 z z'‖ :=
            norm_sub_le _ _
        _ ≤ MR * flatWeight f 0 z + MR * flatWeight f 0 z := add_le_add h1 h2
        _ = 2 * MR * flatWeight f 0 z := by ring
    have hW0 : 0 ≤ flatWeight f 0 z :=
      le_of_lt (flatWeight_pos f 0 z (h.nonnegative 0 hh z))
    have hsq : ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ ^ 2 ≤
        (2 * MR * flatWeight f 0 z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    calc ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ₑ ^ 2
        ≤ ENNReal.ofReal ((2 * MR * flatWeight f 0 z) ^ 2) := by
          rw [Real.eNorm_eq_ofReal_abs]
          have h1' : (ENNReal.ofReal |pr_farK α f D.Φ χ R s z z' -
              pr_farK α f D.Φ χ R t0 z z'|) ^ 2 =
              ENNReal.ofReal (|pr_farK α f D.Φ χ R s z z' -
                pr_farK α f D.Φ χ R t0 z z'| ^ 2) :=
            (ENNReal.ofReal_pow (abs_nonneg _) 2).symm
          rw [h1']
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [Real.norm_eq_abs] using hsq
      _ = B z := by
          dsimp [B]
          rw [mul_pow, ← ENNReal.ofReal_pow hW0 2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hpt : ∀ z z' : Phase, Tendsto (fun s : ℝ =>
      ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ₑ ^ 2)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    intro z z'
    have hcont := (flat_farK_continuousOn_time h hα D hχ hR z z').continuousWithinAt ht0
    have hsub : Tendsto (fun s : ℝ =>
        pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z')
        (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
      simpa using hcont.sub_const (pr_farK α f D.Φ χ R t0 z z')
    have h3 : Tendsto (fun s : ℝ =>
        ‖pr_farK α f D.Φ χ R s z z' - pr_farK α f D.Φ χ R t0 z z'‖ₑ)
        (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
      have hcontE : Continuous (fun x : ℝ => ‖x‖ₑ) := continuous_eNorm
      have hbase := (hcontE.tendsto (0 : ℝ)).comp hsub
      simpa [Function.comp_def] using hbase
    have h4 := ((ENNReal.continuous_pow 2).tendsto (0 : ENNReal)).comp h3
    simpa [Function.comp_def] using h4
  have hinner : ∀ z : Phase, Tendsto (fun s : ℝ =>
      ∫⁻ y : Phase, ‖pr_farK α f D.Φ χ R s z y - pr_farK α f D.Φ χ R t0 z y‖ₑ ^ 2
        ∂(vlasovMeasure f 0))
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    intro z
    have key := tendsto_lintegral_filter_of_dominated_convergence (μ := vlasovMeasure f 0)
      (l := 𝓝[profileTimeInterval T] t0)
      (F := fun s y => ‖pr_farK α f D.Φ χ R s z y - pr_farK α f D.Φ χ R t0 z y‖ₑ ^ 2)
      (f := fun _ => 0) (fun _ => B z)
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hmap : Measurable (fun y : Phase => (z, y)) :=
          (measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id
        have hm1 : Measurable (fun y : Phase => pr_farK α f D.Φ χ R s z y) := by
          have h1 := (flat_pr_farK_measurable h hα D hχ hR hs).comp hmap
          simpa [Function.uncurry, Function.comp_def] using h1
        have hm2 : Measurable (fun y : Phase => pr_farK α f D.Φ χ R t0 z y) := by
          have h1 := (flat_pr_farK_measurable h hα D hχ hR ht0).comp hmap
          simpa [Function.uncurry, Function.comp_def] using h1
        exact (hm1.sub hm2).eNorm.pow_const 2)
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ae_of_all _ fun y => hBbound s hs z y)
      (by
        show ∫⁻ _y : Phase, B z ∂(vlasovMeasure f 0) ≠ ⊤
        rw [lintegral_const, measure_univ, mul_one]
        exact hBfin z)
      (ae_of_all _ fun y => hpt z y)
    simpa using key
  have hout := tendsto_lintegral_filter_of_dominated_convergence (μ := vlasovMeasure f 0)
    (l := 𝓝[profileTimeInterval T] t0)
    (F := fun s z => ∫⁻ y : Phase,
      ‖pr_farK α f D.Φ χ R s z y - pr_farK α f D.Φ χ R t0 z y‖ₑ ^ 2
        ∂(vlasovMeasure f 0))
    (f := fun _ => 0) B
    (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h1 : Measurable (fun p : Phase × Phase =>
          pr_farK α f D.Φ χ R s p.1 p.2) :=
        flat_pr_farK_measurable h hα D hχ hR hs
      have h2 : Measurable (fun p : Phase × Phase =>
          pr_farK α f D.Φ χ R t0 p.1 p.2) :=
        flat_pr_farK_measurable h hα D hχ hR ht0
      have hpair : Measurable (fun p : Phase × Phase =>
          ‖pr_farK α f D.Φ χ R s p.1 p.2 -
            pr_farK α f D.Φ χ R t0 p.1 p.2‖ₑ ^ 2) := by
        have hsub := (h1.sub h2).eNorm.pow_const 2
        convert hsub using 2
      exact hpair.lintegral_prod_right')
    (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun z => ?_
      calc ∫⁻ y : Phase,
            ‖pr_farK α f D.Φ χ R s z y - pr_farK α f D.Φ χ R t0 z y‖ₑ ^ 2
              ∂(vlasovMeasure f 0)
          ≤ ∫⁻ _y : Phase, B z ∂(vlasovMeasure f 0) :=
            lintegral_mono fun y => hBbound s hs z y
        _ = B z := by rw [lintegral_const, measure_univ, mul_one])
    (by
      show ∫⁻ z : Phase, B z ∂(vlasovMeasure f 0) ≠ ⊤
      exact hBint_ne)
    (ae_of_all _ fun z => hinner z)
  unfold pr_farL
  simpa using hout

/-- Operator-norm continuity of any representative family of the regularised
far kernel on `[0,T+1]`. -/
theorem flat_farOp_tendsto_norm {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R)
    {Tfar : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hTfar : ∀ t ∈ profileTimeInterval T,
      RepresentsIntegralOperator (pr_farK α f D.Φ χ R t) (Tfar t))
    {t0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T) :
    Tendsto Tfar (𝓝[profileTimeInterval T] t0) (𝓝 (Tfar t0)) := by
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hwpos : ∀ z : Phase, 0 < flatWeight f 0 z :=
    fun z => flatWeight_pos f 0 z (h.nonnegative 0 hh z)
  have hwmeas : Measurable (flatWeight f 0) :=
    flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
  obtain ⟨Cr, Cc, hsch⟩ := flat_far_weighted_schur_uniform h hα D hχ hR
  obtain ⟨Cf, hCf0, hCfb⟩ := flat_farL_upper h hα D hχ hR ht0
  have hL := flat_farL_tendsto h hα D hχ hR ht0
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsq : Tendsto (fun s : ℝ => Real.sqrt (pr_farL (α := α) f D.Φ χ R s t0).toReal)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL).sqrt
    simpa using h1
  rw [Metric.tendsto_nhds] at hsq
  filter_upwards [hsq ε hε, self_mem_nhdsWithin] with s hs1 hs2
  have hIntS : ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      ∀ᵐ x ∂(vlasovMeasure f 0),
        Integrable (fun y : Phase => pr_farK α f D.Φ χ R s x y * (g : Phase → ℝ) y)
          (vlasovMeasure f 0) := by
    intro g
    exact ws_integrable_ae (μ := vlasovMeasure f 0)
      (K := pr_farK α f D.Φ χ R s) (w := flatWeight f 0)
      (flat_pr_farK_measurable h hα D hχ hR hs2) hwpos hwmeas
      (Filter.Eventually.of_forall fun z => (hsch s hs2).1 z)
      (Filter.Eventually.of_forall fun z' => (hsch s hs2).2 z') g
  have hIntT : ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      ∀ᵐ x ∂(vlasovMeasure f 0),
        Integrable (fun y : Phase => pr_farK α f D.Φ χ R t0 x y * (g : Phase → ℝ) y)
          (vlasovMeasure f 0) := by
    intro g
    exact ws_integrable_ae (μ := vlasovMeasure f 0)
      (K := pr_farK α f D.Φ χ R t0) (w := flatWeight f 0)
      (flat_pr_farK_measurable h hα D hχ hR ht0) hwpos hwmeas
      (Filter.Eventually.of_forall fun z => (hsch t0 ht0).1 z)
      (Filter.Eventually.of_forall fun z' => (hsch t0 ht0).2 z') g
  have hsub := pr_represent_sub (hTfar s hs2) (hTfar t0 ht0) hIntS hIntT
  have hKm : Measurable (Function.uncurry (fun x y : Phase =>
      pr_farK α f D.Φ χ R s x y - pr_farK α f D.Φ χ R t0 x y)) := by
    have h1 := flat_pr_farK_measurable h hα D hχ hR hs2
    have h2 := flat_pr_farK_measurable h hα D hχ hR ht0
    have hsubm := h1.sub h2
    convert hsubm using 2
    ext p
    simp [Function.uncurry, Pi.sub_apply]
  have hLtop : pr_farL (α := α) f D.Φ χ R s t0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCfb s hs2)
  have hop := pr_hs_op_le (μ := vlasovMeasure f 0)
    (K := fun x y : Phase => pr_farK α f D.Φ χ R s x y - pr_farK α f D.Φ χ R t0 x y)
    (T := Tfar s - Tfar t0) hKm hsub hLtop rfl
  have hε' := hs1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hε'
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hop hε'

end RieszChaos.FlatM4

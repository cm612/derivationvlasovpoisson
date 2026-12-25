module

public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.Proofs.RegKernelPhys
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.Proofs.RegKernelFamily

/-!
# Smoothness of the soft regularised pulled-back kernel (m1)

Soft-interval analogues of the `RegKernel*` results for the regularised
pulled-back kernel
`regularisedPulledBackKernel 2 χ R f Φ`
of a `SoftProfileCoulomb T0 f` and a `SoftVlasovFrameFields T0 f Φ`.

The only input which is not a consequence of `SoftRegularity` as stated
(joint `C¹` in `(t,z)`, slice `C^∞`, uniform rapid decay through order two)
is the joint continuity of the second phase derivative of `f`,
`hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
  (softTimeInterval T0 ×ˢ univ)`.
It is isolated as an explicit hypothesis `hD2` in every declaration that uses it.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Flow regularity of a soft Vlasov frame -/

theorem ecm1_flow_dist_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hf.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hCo : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖vlasovField 2 f t z - vlasovField 2 f t z'‖ ≤ max 1 (2 * L) * ‖z - z'‖ :=
    fun t ht z z' => rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ softTimeInterval T0,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (vlasovField 2 f t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    rw [hK, dist_eq_norm, dist_eq_norm]
    exact hCo t ht x y
  have hcont : ∀ w : Phase, ContinuousOn (fun r => Φ r 0 w) (softTimeInterval T0) :=
    fun w => ecm1_flow_time_continuousOn hΦ w
  have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) T0,
      HasDerivWithinAt (fun r => Φ r 0 w) (vlasovField 2 f r (Φ r 0 w)) (Ici r) r := by
    intro w r hr
    have hrS : r ∈ softTimeInterval T0 := ⟨hr.1, hr.2.le⟩
    have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
    have h := hΦ.deriv r hrS 0 h0 w
    have hnhds : softTimeInterval T0 ∈ 𝓝[Ici r] r := by
      apply Filter.mem_of_superset (Icc_mem_nhdsGE (show r < T0 from hr.2))
      exact Icc_subset_Icc_left hr.1
    exact h.mono_of_mem_nhdsWithin hnhds
  refine ⟨Real.exp (max 1 (2 * L) * T0), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have ha : dist (Φ 0 0 z) (Φ 0 0 z') ≤ dist z z' := by
    rw [hΦ.identity 0 h0 z, hΦ.identity 0 h0 z']
  have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun r => vlasovField 2 f r) (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := T0)
    (f := fun r => Φ r 0 z) (g := fun r => Φ r 0 z') (δ := dist z z')
    (fun r hr => hvLip r ⟨hr.1, hr.2.le⟩) (hcont z) (hder z) (fun _ _ => mem_univ _)
    (hcont z') (hder z') (fun _ _ => mem_univ _) ha
  have hgt := hg t ⟨ht.1, ht.2⟩
  have hexp : Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) ≤
      Real.exp (max 1 (2 * L) * T0) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    nlinarith [ht.2, hC0]
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  calc dist (Φ t 0 z) (Φ t 0 z') ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) := hgt
    _ ≤ dist z z' * Real.exp (max 1 (2 * L) * T0) := mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 (2 * L) * T0) * dist z z' := by ring

theorem ecm1_flow_contDiff {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun w : Phase => Φ t 0 w) := by
  have hw : ContDiffOn ℝ 1 (fun w : Phase => (t, w)) (univ : Set Phase) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := hΦ.contDiffOn.comp hw (fun w _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h

theorem ecm1_flow_fderiv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := ecm1_flow_dist_le hf hΦ hT0
  refine ⟨M, hM0, fun t ht z => ?_⟩
  have hLip : LipschitzWith M.toNNReal (fun w : Phase => Φ t 0 w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact hM t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ (M.toNNReal : ℝ) := h
    _ = M := Real.coe_toNNReal _ hM0

theorem ecm1_flow_fderiv_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ p.1 0 w) p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
  rk_slice_fderiv_gen_continuousOn (F := fun p : ℝ × Phase => Φ p.1 0 p.2)
    (uniqueDiffOn_Icc hT0) hΦ.contDiffOn

/-! ## Regularised field: pointwise derivative and bounds -/

theorem ecm1_field_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) (x : Pos) :
    HasFDerivAt (fun y : Pos => regularisedRieszField 2 χ R f t y)
      (rkFieldDeriv 2 χ R f t x) x := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hρc : Continuous (spatialDensity f t) := soft_spatialDensity_continuous hf ht
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    ecm1_spatialDensity_integrable hf ht
  have hKc : Continuous (regularisedKernel 2 χ R) := hK.continuous
  have hKb := pr_regKernel_bound hα hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel 2 χ R)) :=
    hK.continuous_fderiv one_ne_zero
  have hKd : ∀ w : Pos, HasFDerivAt (regularisedKernel 2 χ R)
      (fderiv ℝ (regularisedKernel 2 χ R) w) w := fun w =>
    ((hK.differentiable (by norm_num)) w).hasFDerivAt
  unfold rkFieldDeriv regularisedRieszField
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x y => spatialDensity f t y • regularisedKernel 2 χ R (x - y))
    (F' := fun x y => spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ R) (x - y))
    (x₀ := x) (s := univ) (bound := fun y => D * ‖spatialDensity f t y‖)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_)
  · exact Filter.Eventually.of_forall fun x' =>
      ((hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  · refine Integrable.mono' (hρI.norm.mul_const (R ^ (-2 : ℝ))) ?_ ?_
    · exact (hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
  · exact (hρc.smul (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    rw [norm_smul, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
  · exact hρI.norm.const_mul D
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    have hsub : HasFDerivAt (fun w : Pos => w - y) (ContinuousLinearMap.id ℝ Pos) x' :=
      (hasFDerivAt_id x').sub_const y
    have h1 := HasFDerivAt.comp x' (g := regularisedKernel 2 χ R)
      (f := fun w : Pos => w - y) (hKd ((fun w : Pos => w - y) x')) hsub
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul (spatialDensity f t y)

theorem ecm1_field_fderiv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖rkFieldDeriv 2 χ R f t x‖ ≤ D := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  refine ⟨D, hD0, fun t ht x => ?_⟩
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    ecm1_spatialDensity_integrable hf ht
  have hρ0 : ∀ y, 0 ≤ spatialDensity f t y := fun y => ecm1_spatialDensity_nonneg hf ht y
  unfold rkFieldDeriv
  have hint := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ R) (x - y))
    (g := fun y => D * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD (x - y)) (hρ0 y))
  rw [integral_const_mul, ecm1_spatialDensity_integral hf hΦ hT0 ht, mul_one] at hint
  exact hint

theorem ecm1_field_fderiv_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => rkFieldDeriv 2 χ R f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := soft_exists_spatialMajorant hf hT0
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel 2 χ R)) :=
    hK.continuous_fderiv one_ne_zero
  unfold rkFieldDeriv
  refine continuousOn_of_dominated (bound := fun y => D * W y) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((soft_spatialDensity_continuous hf hp.1).smul
      (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, mul_comm D]
    have h1 : ‖spatialDensity f p.1 y‖ ≤ W y := by
      rw [Real.norm_eq_abs]
      exact hWb p.1 hp.1 y
    exact mul_le_mul h1 (hD _) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact hWint.const_mul D
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
      (soft_spatialDensity_continuousOn hf.regularity).comp
        (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hDK : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (regularisedKernel 2 χ R) (p.2 - y))
        (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
      (hDc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hDK


theorem ecm1_mass_one {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∫ z : Phase, f t z = 1 := by
  have hI := hf.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] f t := by
    filter_upwards with z
    exact (SoftProfileCoulomb.positive_at hf ht z).le
  have h1 : (vlasovMeasure f t) Set.univ = ENNReal.ofReal (∫ z : Phase, f t z) := by
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal hI hnn]
  rw [ecm1_vlasovMeasure_univ_eq_one hf hΦ hT0 ht] at h1
  have h2 : ENNReal.ofReal (∫ z : Phase, f t z) = 1 := h1.symm
  exact ENNReal.ofReal_eq_one.mp h2

lemma ecm1_slice_contDiff {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (n : ℕ) :
    ContDiff ℝ n (f t) :=
  (hf.regularity.slice_contDiff t ht).of_le (by exact_mod_cast le_top)

/-! ## Physical regularised kernel: differentiability and continuity -/

theorem ecm1_rkG_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (p : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => rkG 2 χ R f t q) (rkDG 2 χ R f t p) p := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hKd : HasFDerivAt (regularisedKernel 2 χ R)
      (fderiv ℝ (regularisedKernel 2 χ R) (p.1.1 - p.2.1)) (p.1.1 - p.2.1) :=
    ((hK.differentiable (by norm_num)) _).hasFDerivAt
  have hsub : HasFDerivAt (fun q : Phase × Phase => q.1.1 - q.2.1) (rkL1 - rkL2) p :=
    (hasFDerivAt_fst.fst).sub (hasFDerivAt_snd.fst)
  have hKc := hKd.comp p hsub
  have hEd : HasFDerivAt (fun y : Pos => regularisedRieszField 2 χ R f t y)
      (rkFieldDeriv 2 χ R f t p.1.1) p.1.1 :=
    ecm1_field_hasFDerivAt hf hT0 hχ hR ht p.1.1
  have hEc := hEd.comp p (hasFDerivAt_fst.fst)
  exact hKc.sub hEc

theorem ecm1_rkPhys_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (p : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => rkPhys 2 χ R f t q) (rkDg 2 χ R f t p) p := by
  have hC2 : ContDiff ℝ 2 (f t) := ecm1_slice_contDiff hf ht 2
  have hpos : ∀ w, 0 < f t w := fun w => SoftProfileCoulomb.positive_at hf ht w
  have hψ : HasFDerivAt (fun q : Phase × Phase => velocityScore f t q.1)
      ((rkScoreDeriv f t p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) p :=
    (rk_velocityScore_hasFDerivAt hC2 hpos p.1).comp p hasFDerivAt_fst
  have hi := HasFDerivAt.inner ℝ hψ (ecm1_rkG_hasFDerivAt hf hΦ hT0 hχ hR ht p)
  unfold rkPhys rkDg
  exact hi

theorem ecm1_rkG_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkG 2 χ R f P.1 P.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hdiff1 : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1 - P.2.2.1) := by fun_prop
  have hdiff1' : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1) := by fun_prop
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have h1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedKernel 2 χ R
      (P.2.1.1 - P.2.2.1)) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (hK.continuous.comp hdiff1).continuousOn
  have h2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedRieszField 2 χ R f P.1
      P.2.1.1) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Pos => regularisedRieszField 2 χ R f p.1 p.2)
      (ecm1_regField_continuousOn hf hT0 hχ hR)
      (continuous_fst.prodMk hdiff1').continuousOn hmap2
  exact h1.sub h2

theorem ecm1_rkPhys_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkPhys 2 χ R f P.1 P.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => velocityScore f P.1 P.2.1)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (soft_velocityScore_continuousOn hf hT0) hcont1 hmap1
  exact hψ.inner (ecm1_rkG_continuousOn hf hΦ hT0 hχ hR)

/-! ## Frame pair derivative and pulled-back kernel derivatives -/

theorem ecm1_flowPair_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) (q : Phase × Phase) :
    HasFDerivAt (fun p : Phase × Phase => (Φ r 0 p.1, Φ r 0 p.2)) (rkFlowPair Φ r q) q := by
  have hC1 : ContDiff ℝ 1 (fun w : Phase => Φ r 0 w) := ecm1_flow_contDiff hΦ hr
  have h1 : HasFDerivAt (fun w : Phase => Φ r 0 w) (fderiv ℝ (fun w : Phase => Φ r 0 w) q.1)
      q.1 := ((hC1.differentiable (by norm_num)) q.1).hasFDerivAt
  have h2 : HasFDerivAt (fun w : Phase => Φ r 0 w) (fderiv ℝ (fun w : Phase => Φ r 0 w) q.2)
      q.2 := ((hC1.differentiable (by norm_num)) q.2).hasFDerivAt
  exact (h1.comp q hasFDerivAt_fst).prodMk (h2.comp q hasFDerivAt_snd)

theorem ecm1_family_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) (q : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase =>
        regularisedPulledBackKernel 2 χ R f Φ r q.1 q.2)
      ((rkDg 2 χ R f r (Φ r 0 q.1, Φ r 0 q.2)).comp (rkFlowPair Φ r q)) q := by
  have hP := ecm1_rkPhys_hasFDerivAt hf hΦ hT0 hχ hR hr (Φ r 0 q.1, Φ r 0 q.2)
  have hF := ecm1_flowPair_hasFDerivAt hf hΦ hT0 hr q
  exact hP.comp q hF

theorem ecm1_rkDg_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (v : Phase × Phase) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDg 2 χ R f P.1 P.2 v)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hpos : ∀ p : ℝ × Phase, p ∈ softTimeInterval T0 ×ˢ (univ : Set Phase) → 0 < f p.1 p.2 :=
    fun p hp => SoftProfileCoulomb.positive_at hf hp.1 p.2
  have hK := rk_regKernel_contDiff (show (1 : ℝ) < 2 by norm_num) hχ hR
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hfc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) := hf.classical.contDiffOn.continuousOn
  have hD : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    soft_continuousOn_fderiv_slice hf.classical hT0
  have hψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => velocityScore f P.1 P.2.1)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (soft_velocityScore_continuousOn hf hT0).comp hcont1 hmap1
  have hDψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkScoreDeriv f P.1 P.2.1)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
    have h : ContinuousOn (fun p : ℝ × Phase => rkScoreDeriv f p.1 p.2)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
      rk_scoreDeriv_continuousOn hpos hfc hD hD2
    exact ContinuousOn.comp (g := fun p : ℝ × Phase => rkScoreDeriv f p.1 p.2)
      (f := fun P : ℝ × (Phase × Phase) => (P.1, P.2.1)) h hcont1 hmap1
  have hfd : Continuous (fderiv ℝ (regularisedKernel 2 χ R)) := hK.continuous_fderiv (by norm_num)
  have hdiff1 : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1 - P.2.2.1) := by fun_prop
  have hdiff1' : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1) := by fun_prop
  have hG : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkG 2 χ R f P.1 P.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
    have h1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedKernel 2 χ R
        (P.2.1.1 - P.2.2.1)) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
      (hK.continuous.comp hdiff1).continuousOn
    have h2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedRieszField 2 χ R f P.1
        P.2.1.1) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
      (ecm1_regField_continuousOn hf hT0 hχ hR).comp
        (continuous_fst.prodMk hdiff1').continuousOn hmap2
    exact h1.sub h2
  have hDG : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDG 2 χ R f P.1 P.2 v)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
    have h3 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
        fderiv ℝ (regularisedKernel 2 χ R) (P.2.1.1 - P.2.2.1) (v.1.1 - v.2.1))
        (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
      (hfd.comp hdiff1).continuousOn.clm_apply continuousOn_const
    have h4 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
        rkFieldDeriv 2 χ R f P.1 P.2.1.1 v.1.1)
        (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
      ((ecm1_field_fderiv_continuousOn hf hT0 hχ hR).comp
        (continuous_fst.prodMk hdiff1').continuousOn hmap2).clm_apply continuousOn_const
    exact (h3.sub h4).congr (fun P _ => rk_rkDG_apply 2 χ R f P.1 P.2 v)
  have hA : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      ⟪rkScoreDeriv f P.1 P.2.1 v.1, rkG 2 χ R f P.1 P.2⟫_ℝ)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (hDψ.clm_apply continuousOn_const).inner hG
  have hB : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      ⟪velocityScore f P.1 P.2.1, rkDG 2 χ R f P.1 P.2 v⟫_ℝ)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    hψ.inner hDG
  exact (hA.add hB).congr (fun P _ => rk_rkDg_apply 2 χ R f P.1 P.2 v)


theorem ecm1_rkDg_clm_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDg 2 χ R f P.1 P.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
  rk_clm_continuousOn_of_apply _ (fun v => ecm1_rkDg_continuousOn hf hT0 hD2 hχ hR v)

theorem ecm1_rkG_norm_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (p : Phase × Phase) :
    ‖rkG 2 χ R f t p‖ ≤ 2 * R ^ (-2 : ℝ) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  unfold rkG
  have hE : ‖regularisedRieszField 2 χ R f t p.1.1‖ ≤ R ^ (-2 : ℝ) :=
    ecm1_kernel_field_bound hf hΦ hT0 ht (fun y => pr_regKernel_bound hα hχ hR y) p.1.1
  have h := (norm_sub_le _ _).trans (add_le_add (pr_regKernel_bound hα hχ hR (p.1.1 - p.2.1)) hE)
  linarith

theorem ecm1_rkDg_norm_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ p : Phase × Phase,
      ‖rkDg 2 χ R f t p‖ ≤ C := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  obtain ⟨D1, hD10, hD1⟩ := ecm1_field_fderiv_bound hf hΦ hT0 hχ hR
  have hRα : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg hR.le _
  have hCg0 : 0 ≤ (2 * Lψ) * (2 * R ^ (-2 : ℝ)) + B * (2 * D + D1) := by
    have h1 : 0 ≤ (2 * Lψ) * (2 * R ^ (-2 : ℝ)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ B * (2 * D + D1) := mul_nonneg hB0 (by linarith)
    linarith
  refine ⟨(2 * Lψ) * (2 * R ^ (-2 : ℝ)) + B * (2 * D + D1), hCg0, fun t ht p => ?_⟩
  have hC2 : ContDiff ℝ 2 (f t) := ecm1_slice_contDiff hf ht 2
  have hpos : ∀ w, 0 < f t w := fun w => SoftProfileCoulomb.positive_at hf ht w
  have hsc : ∀ z, ‖rkScoreDeriv f t z‖ ≤ 2 * Lψ := fun z => by
    have h := rk_velocityScore_fderiv_bound (g := fun w => velocityScore f t w) (L := Lψ)
      (fun z z' => hLψ t ht z z') hLψ0 z
    rwa [(rk_velocityScore_hasFDerivAt hC2 hpos z).fderiv] at h
  have hGn := ecm1_rkG_norm_le hf hΦ hT0 hχ hR ht p
  refine ContinuousLinearMap.opNorm_le_bound _ hCg0 (fun v => ?_)
  have hv11 : ‖v.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
  have hv21 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hsd : ‖rkScoreDeriv f t p.1 v.1‖ ≤ (2 * Lψ) * ‖v‖ :=
    (rk_apply_le (hsc p.1) v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (by linarith))
  have hDG : ‖rkDG 2 χ R f t p v‖ ≤ (2 * D + D1) * ‖v‖ := by
    rw [rk_rkDG_apply]
    have hnorm : ‖v.1.1 - v.2.1‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by linarith)
    have h1 : ‖fderiv ℝ (regularisedKernel 2 χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ ≤
        D * (2 * ‖v‖) :=
      (rk_apply_le (hD _) _).trans (mul_le_mul_of_nonneg_left hnorm hD0)
    have h2 : ‖rkFieldDeriv 2 χ R f t p.1.1 v.1.1‖ ≤ D1 * ‖v‖ :=
      (rk_apply_le (hD1 t ht _) _).trans (mul_le_mul_of_nonneg_left hv11 hD10)
    calc _ ≤ ‖fderiv ℝ (regularisedKernel 2 χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ +
          ‖rkFieldDeriv 2 χ R f t p.1.1 v.1.1‖ := norm_sub_le _ _
      _ ≤ D * (2 * ‖v‖) + D1 * ‖v‖ := add_le_add h1 h2
      _ = (2 * D + D1) * ‖v‖ := by ring
  calc ‖rkDg 2 χ R f t p v‖
      = ‖⟪rkScoreDeriv f t p.1 v.1, rkG 2 χ R f t p⟫_ℝ +
          ⟪velocityScore f t p.1, rkDG 2 χ R f t p v⟫_ℝ‖ := by rw [rk_rkDg_apply]
    _ ≤ ‖⟪rkScoreDeriv f t p.1 v.1, rkG 2 χ R f t p⟫_ℝ‖ +
          ‖⟪velocityScore f t p.1, rkDG 2 χ R f t p v⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ((2 * Lψ) * ‖v‖) * (2 * R ^ (-2 : ℝ)) + B * ((2 * D + D1) * ‖v‖) :=
        add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul hsd hGn (norm_nonneg _)
            (mul_nonneg (by linarith) (norm_nonneg _))))
          ((norm_inner_le_norm _ _).trans (mul_le_mul (hB t ht p.1) hDG (norm_nonneg _) hB0))
    _ = ((2 * Lψ) * (2 * R ^ (-2 : ℝ)) + B * (2 * D + D1)) * ‖v‖ := by ring

theorem ecm1_flowPair_norm_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ q : Phase × Phase,
      ‖rkFlowPair Φ t q‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := ecm1_flow_fderiv_bound hf hΦ hT0
  refine ⟨M, hM0, fun t ht q => ContinuousLinearMap.opNorm_le_bound _ hM0 (fun v => ?_)⟩
  have h1 : ‖fderiv ℝ (fun w : Phase => Φ t 0 w) q.1 v.1‖ ≤ M * ‖v‖ :=
    (rk_apply_le (hM t ht q.1) v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) hM0)
  have h2 : ‖fderiv ℝ (fun w : Phase => Φ t 0 w) q.2 v.2‖ ≤ M * ‖v‖ :=
    (rk_apply_le (hM t ht q.2) v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hM0)
  show ‖(fderiv ℝ (fun w : Phase => Φ t 0 w) q.1 v.1,
    fderiv ℝ (fun w : Phase => Φ t 0 w) q.2 v.2)‖ ≤ M * ‖v‖
  rw [Prod.norm_def]
  exact max_le h1 h2

theorem ecm1_flowPair_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkFlowPair Φ P.1 P.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hcont2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  refine rk_clm_continuousOn_of_apply _ (fun v => ?_)
  have g1 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun w : Phase => Φ P.1 0 w) P.2.1 v.1)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ((ecm1_flow_fderiv_continuousOn hΦ hT0).comp
      (g := fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ p.1 0 w) p.2) hcont1 hmap1).clm_apply
      continuousOn_const
  have g2 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun w : Phase => Φ P.1 0 w) P.2.2 v.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ((ecm1_flow_fderiv_continuousOn hΦ hT0).comp
      (g := fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ p.1 0 w) p.2) hcont2 hmap2).clm_apply
      continuousOn_const
  exact (g1.prodMk g2).congr (fun P _ => rfl)

theorem ecm1_pairMap_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2)))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hcont2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hΦ1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => Φ P.1 0 P.2.1)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
      hΦ.contDiffOn.continuousOn hcont1 hmap1
  have hΦ2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => Φ P.1 0 P.2.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
      hΦ.contDiffOn.continuousOn hcont2 hmap2
  exact continuousOn_fst.prodMk (hΦ1.prodMk hΦ2)

theorem ecm1_family_cont {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ R f Φ p.1 p.2.1 p.2.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
  ContinuousOn.comp (g := fun p : ℝ × (Phase × Phase) => rkPhys 2 χ R f p.1 p.2)
    (f := fun P : ℝ × (Phase × Phase) => (P.1, (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2)))
    (ecm1_rkPhys_continuousOn hf hΦ hT0 hχ hR)
    (ecm1_pairMap_continuousOn hΦ hT0)
    (fun P hP => ⟨hP.1, mem_univ _⟩)

theorem ecm1_family_dcont {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase =>
        regularisedPulledBackKernel 2 χ R f Φ P.1 q.1 q.2) P.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hD1 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      rkDg 2 χ R f P.1 (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × (Phase × Phase) => rkDg 2 χ R f p.1 p.2)
      (f := fun P : ℝ × (Phase × Phase) => (P.1, (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2)))
      (ecm1_rkDg_clm_continuousOn hf hT0 hD2 hχ hR)
      (ecm1_pairMap_continuousOn hΦ hT0)
      (fun P hP => ⟨hP.1, mem_univ _⟩)
  have hH := ContinuousOn.clm_comp hD1 (ecm1_flowPair_continuousOn hf hΦ hT0)
  exact hH.congr (fun P hP =>
    (ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR hP.1 P.2).fderiv)

theorem ecm1_family_diff {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun q : Phase × Phase =>
      regularisedPulledBackKernel 2 χ R f Φ r q.1 q.2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun q => (ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR hr q).differentiableAt, ?_⟩
  have hc : Continuous (fun q : Phase × Phase => ((r, q) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn (fun q : Phase × Phase => fderiv ℝ
      (fun q' : Phase × Phase =>
        regularisedPulledBackKernel 2 χ R f Φ r q'.1 q'.2) q)
      (univ : Set (Phase × Phase)) :=
    ContinuousOn.comp (g := fun P : ℝ × (Phase × Phase) => fderiv ℝ
      (fun q' : Phase × Phase =>
        regularisedPulledBackKernel 2 χ R f Φ P.1 q'.1 q'.2) P.2)
      (f := fun q : Phase × Phase => ((r, q) : ℝ × (Phase × Phase)))
      (ecm1_family_dcont hf hΦ hT0 hD2 hχ hR) hc.continuousOn
      (fun q _ => ⟨hr, mem_univ _⟩)
  exact continuousOn_univ.mp hcomp


/-! ## Separate centring of the soft regularised kernel -/

theorem ecm1_score_inner {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hne : f t z ≠ 0 := (SoftProfileCoulomb.positive_at hf ht z).ne'
  have hd : Differentiable ℝ (f t) :=
    (hf.regularity.slice_contDiff t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp

theorem ecm1_decay_fderiv {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hf.regularity.rapid_decay 1 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_one] at hk
  have hD : 0 ≤ ‖fderiv ℝ (f t) z‖ := norm_nonneg _
  have hinv : japaneseBracket z ^ (-(8 : ℝ)) = (japaneseBracket z ^ 8)⁻¹ := by
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_natCast]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 8 ≤
      ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

theorem ecm1_velocity_pointwise {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    (G : Pos → Pos) (z : Phase) :
    f t z * ⟪velocityScore f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1) := by
  rw [ecm1_score_inner hf ht z (G z.1)]
  exact pr_clm_expand ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)

theorem ecm1_velocity_centring {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫ z : Phase, ⟪velocityScore f t z, G z.1⟫_ℝ ∂(vlasovMeasure f t) = 0 := by
  rw [ecm1_vlasov_integral hf ht]
  simp_rw [smul_eq_mul]
  have hD : Differentiable ℝ (f t) :=
    (hf.regularity.slice_contDiff t ht).differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (f t)) :=
    (hf.regularity.slice_contDiff t ht).continuous_fderiv (by simp)
  obtain ⟨C, hC0, hCf⟩ := ecm1_decay_value hf
  obtain ⟨C1, hC10, hC1⟩ := ecm1_decay_fderiv hf
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * f t z) := by
    intro i
    refine pr_integrable_of_G_bound (M := C) hG ?_ hC0 ?_
    · exact ((hmG i).mul (hf.regularity.slice_contDiff t ht).continuous.measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * f t z‖ = ‖(G z.1) i‖ * ‖f t z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (C * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hCf t ht z) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C1 * K) hG ?_ (mul_nonneg hC10 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ ≤
          (C1 * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hC1 t ht z) le_rfl (norm_nonneg _)
          (mul_nonneg hC10 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C1 * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C1 * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  simp_rw [ecm1_velocity_pointwise hf ht G]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := f t)
    (dir := (0, EuclideanSpace.single i 1)) hD (fun z s => by simp) (hint1 i) (hint2 i)

theorem ecm1_bounded_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z : Phase => f t z • G (x - z.1)) (volume : Measure Phase) := by
  refine Integrable.mono' ((hf.classical.integrable t ht).norm.const_mul M) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((hf.regularity.slice_contDiff t ht).continuous.measurable.smul
      (hGm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem ecm1_fubini_bounded {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z : Phase, f t z • G (x - z.1) = ∫ y : Pos, spatialDensity f t y • G (x - y) := by
  have hF := ecm1_bounded_integrable hf ht hGm hGb x
  have hF' : Integrable (fun z : Phase => f t z • G (x - z.1))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hF
  rw [Measure.volume_eq_prod, integral_prod _ hF']
  congr 1
  funext y
  simp only [spatialDensity]
  exact integral_smul_const _ _

theorem ecm1_mean_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z' : Phase => G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))
      (vlasovMeasure f t) := by
  rw [ecm1_vlasov_integrable hf ht]
  have e : (fun z' : Phase => f t z' • (G (x - z'.1) -
        ∫ y : Pos, spatialDensity f t y • G (x - y))) =
      fun z' => f t z' • G (x - z'.1) - f t z' • ∫ y : Pos, spatialDensity f t y • G (x - y) := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (ecm1_bounded_integrable hf ht hGm hGb x).sub ((hf.classical.integrable t ht).smul_const _)

theorem ecm1_mean_second_bounded {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z' : Phase, (G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))
      ∂(vlasovMeasure f t) = 0 := by
  rw [ecm1_vlasov_integral hf ht]
  simp_rw [smul_sub]
  rw [integral_sub (ecm1_bounded_integrable hf ht hGm hGb x)
    ((hf.classical.integrable t ht).smul_const _),
    ecm1_fubini_bounded hf ht hGm hGb x, integral_smul_const,
    ecm1_mass_one hf hΦ hT0 ht, one_smul, sub_self]

theorem ecm1_regularisedLinearisedKernel_separatelyCentred
    {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsSeparatelyCentredKernel (vlasovMeasure f t)
      (regularisedLinearisedKernel 2 χ R f t) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKm := pr_regKernel_measurable (α := 2) hχ hR
  have hKb : ∀ y, ‖regularisedKernel 2 χ R y‖ ≤ R ^ (-2 : ℝ) :=
    pr_regKernel_bound hα hχ hR
  have hM0 : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg hR.le _
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z' : Phase, ⟪velocityScore f t z,
        regularisedKernel 2 χ R (z.1 - z'.1) -
          ∫ y : Pos, spatialDensity f t y • regularisedKernel 2 χ R (z.1 - y)⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    rw [integral_inner (ecm1_mean_integrable hf ht hKm hKb z.1),
      ecm1_mean_second_bounded hf hΦ hT0 ht hKm hKb z.1, inner_zero_right]
  · show ∫ z : Phase, ⟪velocityScore f t z,
        regularisedKernel 2 χ R (z.1 - z'.1) - regularisedRieszField 2 χ R f t z.1⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    have hGm : Measurable (fun x : Pos =>
        regularisedKernel 2 χ R (x - z'.1) - regularisedRieszField 2 χ R f t x) :=
      (hKm.comp (measurable_id.sub_const _)).sub (ecm1_kernel_field_measurable hf ht hKm)
    have hGb : ∀ x : Pos, ‖regularisedKernel 2 χ R (x - z'.1) -
        regularisedRieszField 2 χ R f t x‖ ≤ R ^ (-2 : ℝ) + R ^ (-2 : ℝ) := fun x =>
      (norm_sub_le _ _).trans (add_le_add (hKb _)
        (ecm1_kernel_field_bound hf hΦ hT0 ht hKb x))
    exact ecm1_velocity_centring hf ht hGm (pr_bounded_weight_integrable hGm hGb)

theorem ecm1_centred_transport {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {t : ℝ} (ht : t ∈ softTimeInterval T0)
    (L : Phase → Phase → ℝ) (hL : IsSeparatelyCentredKernel (vlasovMeasure f t) L) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (fun z z' => L (Φ t 0 z) (Φ t 0 z')) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hid := hΦ.identity
  have hcomp := hΦ.composition
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hcomp 0 h0 t ht 0 h0 z, hid 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hcomp t ht 0 h0 t ht w, hid t ht w]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  have emb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse (hΦ.pushes_measure t ht).measurable
      (by rw [hrange]; exact MeasurableSet.univ)
      (hΦ.pushes_measure_backward t ht).measurable hleft
  have hpm := hΦ.pushes_measure t ht
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z', L (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure f 0) = 0
    have e : ∫ x, L (Φ t 0 z) (Φ t 0 x) ∂(vlasovMeasure f 0) =
        ∫ y, L (Φ t 0 z) y ∂(vlasovMeasure f t) :=
      hpm.integral_comp emb (fun w => L (Φ t 0 z) w)
    rw [e]
    exact hL.1 (Φ t 0 z)
  · show ∫ z, L (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure f 0) = 0
    have e : ∫ x, L (Φ t 0 x) (Φ t 0 z') ∂(vlasovMeasure f 0) =
        ∫ y, L y (Φ t 0 z') ∂(vlasovMeasure f t) :=
      hpm.integral_comp emb (fun w => L w (Φ t 0 z'))
    rw [e]
    exact hL.2 (Φ t 0 z')

theorem ecm1_family_centred {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0)
      (regularisedPulledBackKernel 2 χ R f Φ r) :=
  ecm1_centred_transport hΦ hT0 hr (regularisedLinearisedKernel 2 χ R f r)
    (ecm1_regularisedLinearisedKernel_separatelyCentred hf hΦ hT0 hχ hR hr)


/-- **The smooth regularised kernel family for a soft Coulomb profile**, with the
single extra hypothesis `hD2` of joint continuity of the second phase derivative
of `f`. -/
theorem ecm1_smoothKernelFamily {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    SmoothKernelFamily (vlasovMeasure f 0) (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ R f Φ) := by
  haveI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨M, hM0, hM⟩ := ecm1_regPulled_bound hf hΦ hT0 hχ hR
  obtain ⟨Cg, hCg0, hCg⟩ := ecm1_rkDg_norm_le hf hΦ hT0 hχ hR
  obtain ⟨Mf, hMf0, hMf⟩ := ecm1_flowPair_norm_le hf hΦ hT0
  refine
    { cont := ecm1_family_cont hf hΦ hT0 hχ hR
      bdd := ⟨M, hM0, fun r hr z z' => hM r hr z z'⟩
      diff := fun r hr => ecm1_family_diff hf hΦ hT0 hD2 hχ hR hr
      dcont := ecm1_family_dcont hf hΦ hT0 hD2 hχ hR
      dbdd := ⟨Cg * Mf, mul_nonneg hCg0 hMf0, fun r hr p => ?_⟩
      centred := fun r hr => ecm1_family_centred hf hΦ hT0 hχ hR hr }
  rw [(ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR hr p).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hCg r hr _) (hMf r hr p) (norm_nonneg _) hCg0)

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.ECM1PValueBound
public import RieszChaos.ProofsB.ECM1GradAux
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.HSVolterra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Slot derivatives of a `C¹` phase kernel -/

/-- Partial derivative in the second phase variable, as a linear map on `Phase`. -/
noncomputable def m2_secL (K : Phase → Phase → ℝ) (w z : Phase) : Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)).comp
    (ContinuousLinearMap.inr ℝ Phase Phase)

/-- Partial derivative in the first phase variable, as a linear map on `Phase`. -/
noncomputable def m2_secF (K : Phase → Phase → ℝ) (w z : Phase) : Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (z, w)).comp
    (ContinuousLinearMap.inl ℝ Phase Phase)

lemma m2_inr_norm_le :
    ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  show ‖((0 : Phase), v)‖ ≤ 1 * ‖v‖
  rw [one_mul, Prod.norm_def]
  exact max_le (by simp [norm_nonneg]) (le_refl _)

lemma m2_inl_norm_le :
    ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  show ‖(v, (0 : Phase))‖ ≤ 1 * ‖v‖
  rw [one_mul, Prod.norm_def]
  exact max_le (le_refl _) (by simp [norm_nonneg])

lemma m2_secL_norm_le {K : Phase → Phase → ℝ} {DK : ℝ}
    (hKd : ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x‖ ≤ DK) (w z : Phase) :
    ‖m2_secL K w z‖ ≤ DK := by
  unfold m2_secL
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)‖ *
        ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖
      ≤ DK * 1 := mul_le_mul (hKd (w, z)) m2_inr_norm_le (norm_nonneg _) (by
        exact le_trans (norm_nonneg _) (hKd (w, z)))
    _ = DK := mul_one DK

lemma m2_secF_norm_le {K : Phase → Phase → ℝ} {DK : ℝ}
    (hKd : ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x‖ ≤ DK) (w z : Phase) :
    ‖m2_secF K w z‖ ≤ DK := by
  unfold m2_secF
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (z, w)‖ *
        ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖
      ≤ DK * 1 := mul_le_mul (hKd (z, w)) m2_inl_norm_le (norm_nonneg _) (by
        exact le_trans (norm_nonneg _) (hKd (z, w)))
    _ = DK := mul_one DK

lemma m2_hasFDerivAt_snd_slot {K : Phase → Phase → ℝ}
    (hKd : ContDiff ℝ 1 (fun q : Phase × Phase => K q.1 q.2)) (w z : Phase) :
    HasFDerivAt (fun z' : Phase => K w z') (m2_secL K w z) z := by
  have hF : HasFDerivAt (fun q : Phase × Phase => K q.1 q.2)
      (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (w, z)) (w, z) :=
    ((hKd.differentiable one_ne_zero) (w, z)).hasFDerivAt
  have hlin : HasFDerivAt (fun z' : Phase => ((w, z') : Phase × Phase))
      (ContinuousLinearMap.inr ℝ Phase Phase) z := by
    simpa [ContinuousLinearMap.inr] using
      ((hasFDerivAt_const w z).prodMk (hasFDerivAt_id z))
  exact hF.comp z hlin

lemma m2_hasFDerivAt_fst_slot {K : Phase → Phase → ℝ}
    (hKd : ContDiff ℝ 1 (fun q : Phase × Phase => K q.1 q.2)) (w z : Phase) :
    HasFDerivAt (fun z' : Phase => K z' w) (m2_secF K w z) z := by
  have hF : HasFDerivAt (fun q : Phase × Phase => K q.1 q.2)
      (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (z, w)) (z, w) :=
    ((hKd.differentiable one_ne_zero) (z, w)).hasFDerivAt
  have hlin : HasFDerivAt (fun z' : Phase => ((z', w) : Phase × Phase))
      (ContinuousLinearMap.inl ℝ Phase Phase) z := by
    simpa [ContinuousLinearMap.inl] using
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const w z))
  exact hF.comp z hlin

/-- Joint continuity of `m2_secL` from joint continuity of the phase derivative. -/
lemma m2_secL_cont {K : Phase → Phase → ℝ}
    (hDc : Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :
    Continuous fun p : Phase × Phase => m2_secL K p.1 p.2 :=
  (hDc.clm_comp continuous_const)

lemma m2_secF_cont {K : Phase → Phase → ℝ}
    (hDc : Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :
    Continuous fun p : Phase × Phase => m2_secF K p.1 p.2 := by
  have h2 : Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (p.2, p.1) :=
    hDc.comp (by
      exact (continuous_snd).prodMk (continuous_fst))
  exact h2.clm_comp continuous_const

lemma m2_fst_clm_norm_le :
    ‖(ContinuousLinearMap.fst ℝ Phase Phase : Phase × Phase →L[ℝ] Phase)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  show ‖v.1‖ ≤ 1 * ‖v‖
  rw [one_mul]
  exact norm_fst_le v

lemma m2_snd_clm_norm_le :
    ‖(ContinuousLinearMap.snd ℝ Phase Phase : Phase × Phase →L[ℝ] Phase)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  show ‖v.2‖ ≤ 1 * ‖v‖
  rw [one_mul]
  exact norm_snd_le v

/-- Derivative of the single-`u` kernel `bi_Gk` in its phase variables. -/
noncomputable def m2_DbiGk (μ : Measure Phase) (K P : Phase → Phase → ℝ) (x : Phase × Phase) :
    (Phase × Phase) →L[ℝ] ℝ :=
  -(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
      (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw) +
    (∫ w : Phase,
      P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
      K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
      ∂μ) +
    (∫ w : Phase,
      K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
      P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
      ∂μ)

lemma m2_biGk_single_eq (μ : Measure Phase) (K P : Phase → Phase → ℝ) (x : Phase × Phase) :
    bi_Gk μ (fun _ => K) (fun _ => P) 0 x.1 x.2 =
      -(K x.1 x.2 + K x.2 x.1) +
        (∫ w : Phase, K w x.1 * P w x.2 ∂μ) +
        (∫ w : Phase, P x.1 w * K w x.2 ∂μ) := by
  simp only [bi_Gk, kernelComposition, transposedKernel]

set_option maxHeartbeats 790000 in
lemma m2_biGk_hasFDerivAt {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K P : Phase → Phase → ℝ}
    (hKd : ContDiff ℝ 1 (fun q : Phase × Phase => K q.1 q.2))
    (hPd : ContDiff ℝ 1 (fun q : Phase × Phase => P q.1 q.2))
    (hKdc : Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p)
    (hPdc : Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) p)
    {CK B0 DK DP : ℝ} (hCK0 : 0 ≤ CK) (hB00 : 0 ≤ B0) (hDK0 : 0 ≤ DK) (hDP0 : 0 ≤ DP)
    (hKb : ∀ z z', |K z z'| ≤ CK) (hPb : ∀ z z', |P z z'| ≤ B0)
    (hKbd : ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x‖ ≤ DK)
    (hPbd : ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) x‖ ≤ DP)
    (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => bi_Gk μ (fun _ => K) (fun _ => P) 0 y.1 y.2)
      (m2_DbiGk μ K P x) x := by
  -- derivative of the algebraic part `-(K y.1 y.2 + K y.2 y.1)`
  have hA : HasFDerivAt (fun y : Phase × Phase => K y.1 y.2)
      (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x) x :=
    ((hKd.differentiable one_ne_zero) x).hasFDerivAt
  have hB : HasFDerivAt (fun y : Phase × Phase => K y.2 y.1)
      ((fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw) x := by
    have hF := ((hKd.differentiable one_ne_zero) (x.2, x.1)).hasFDerivAt
    have hlin : HasFDerivAt (fun y : Phase × Phase => ((y.2, y.1) : Phase × Phase))
        kp11Sw x := by
      simpa [kp11Sw] using (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
    exact hF.comp x hlin
  have hP1 : HasFDerivAt (fun y : Phase × Phase => -(K y.1 y.2 + K y.2 y.1))
      (-(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
        (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw)) x :=
    (hA.add hB).neg
  -- first composition integral
  let F1' : (Phase × Phase) → Phase → (Phase × Phase) →L[ℝ] ℝ := fun y w =>
    P w y.2 • ((m2_secL K w y.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
    K w y.1 • ((m2_secL P w y.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
  have hC1 : HasFDerivAt (fun y : Phase × Phase => ∫ w : Phase, K w y.1 * P w y.2 ∂μ)
      (∫ w : Phase, F1' x w ∂μ) x := by
    have hcont_w_K : ∀ y : Phase × Phase, Continuous fun w : Phase => K w y.1 := fun y =>
      hKd.continuous.comp (f := fun w : Phase => (w, y.1))
        (continuous_id.prodMk continuous_const)
    have hcont_w_P : ∀ y : Phase × Phase, Continuous fun w : Phase => P w y.2 := fun y =>
      hPd.continuous.comp (f := fun w : Phase => (w, y.2))
        (continuous_id.prodMk continuous_const)
    have hint : ∀ y : Phase × Phase, Integrable (fun w : Phase => K w y.1 * P w y.2) μ := by
      intro y
      refine Integrable.mono' (integrable_const (CK * B0))
        ((hcont_w_K y).mul (hcont_w_P y)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb w y.1) (hPb w y.2) (abs_nonneg _) hCK0
    have hF'meas : AEStronglyMeasurable (F1' x) μ := by
      have hsecK : Continuous fun w : Phase => m2_secL K w x.1 :=
        (m2_secL_cont hKdc).comp (f := fun w : Phase => (w, x.1))
          (continuous_id.prodMk continuous_const)
      have hsecP : Continuous fun w : Phase => m2_secL P w x.2 :=
        (m2_secL_cont hPdc).comp (f := fun w : Phase => (w, x.2))
          (continuous_id.prodMk continuous_const)
      have hc1 : Continuous fun w : Phase =>
          P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) :=
        (hcont_w_P x).smul (hsecK.clm_comp continuous_const)
      have hc2 : Continuous fun w : Phase =>
          K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) :=
        (hcont_w_K x).smul (hsecP.clm_comp continuous_const)
      exact (hc1.add hc2).aestronglyMeasurable
    have hbound : ∀ᵐ w ∂μ, ∀ y ∈ (Set.univ : Set (Phase × Phase)),
        ‖F1' y w‖ ≤ B0 * DK + CK * DP := by
      refine ae_of_all _ fun w y _ => ?_
      have hA' : ‖(m2_secL K w y.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ DK := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secL K w y.1‖ * ‖(ContinuousLinearMap.fst ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ DK * 1 :=
              mul_le_mul (m2_secL_norm_le hKbd w y.1) m2_fst_clm_norm_le
                (norm_nonneg _) hDK0
          _ = DK := mul_one DK
      have hB' : ‖(m2_secL P w y.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ DP := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secL P w y.2‖ * ‖(ContinuousLinearMap.snd ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ DP * 1 :=
              mul_le_mul (m2_secL_norm_le hPbd w y.2) m2_snd_clm_norm_le
                (norm_nonneg _) hDP0
          _ = DP := mul_one DP
      unfold F1'
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |P w y.2| * ‖(m2_secL K w y.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ B0 * DK :=
        mul_le_mul (hPb w y.2) hA' (norm_nonneg _) hB00
      have h2 : |K w y.1| * ‖(m2_secL P w y.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ CK * DP :=
        mul_le_mul (hKb w y.1) hB' (norm_nonneg _) hCK0
      linarith
    have hdiff : ∀ᵐ w ∂μ, ∀ y ∈ (Set.univ : Set (Phase × Phase)),
        HasFDerivAt (fun y : Phase × Phase => K w y.1 * P w y.2) (F1' y w) y := by
      refine ae_of_all _ fun w y _ => ?_
      have h1 : HasFDerivAt (fun y : Phase × Phase => K w y.1)
          ((m2_secL K w y.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) y :=
        (m2_hasFDerivAt_snd_slot hKd w y.1).comp y hasFDerivAt_fst
      have h2 : HasFDerivAt (fun y : Phase × Phase => P w y.2)
          ((m2_secL P w y.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) y :=
        (m2_hasFDerivAt_snd_slot hPd w y.2).comp y hasFDerivAt_snd
      have := h1.mul h2
      convert this using 1
      unfold F1'
      abel
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun (y : Phase × Phase) (w : Phase) => K w y.1 * P w y.2)
      (F' := F1') (bound := fun _ : Phase => B0 * DK + CK * DP) Filter.univ_mem
      (Filter.Eventually.of_forall fun y =>
        ((hcont_w_K y).mul (hcont_w_P y)).aestronglyMeasurable)
      (hint x) hF'meas hbound (integrable_const _) hdiff
  -- second composition integral
  let F2' : (Phase × Phase) → Phase → (Phase × Phase) →L[ℝ] ℝ := fun y w =>
    K w y.2 • ((m2_secF P w y.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
    P y.1 w • ((m2_secL K w y.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
  have hC2 : HasFDerivAt (fun y : Phase × Phase => ∫ w : Phase, P y.1 w * K w y.2 ∂μ)
      (∫ w : Phase, F2' x w ∂μ) x := by
    have hcont_w_K : ∀ y : Phase × Phase, Continuous fun w : Phase => K w y.2 := fun y =>
      hKd.continuous.comp (f := fun w : Phase => (w, y.2))
        (continuous_id.prodMk continuous_const)
    have hcont_w_P : ∀ y : Phase × Phase, Continuous fun w : Phase => P y.1 w := fun y =>
      hPd.continuous.comp (f := fun w : Phase => (y.1, w))
        (continuous_const.prodMk continuous_id)
    have hint : ∀ y : Phase × Phase, Integrable (fun w : Phase => P y.1 w * K w y.2) μ := by
      intro y
      refine Integrable.mono' (integrable_const (B0 * CK))
        ((hcont_w_P y).mul (hcont_w_K y)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hPb y.1 w) (hKb w y.2) (abs_nonneg _) hB00
    have hF'meas : AEStronglyMeasurable (F2' x) μ := by
      have hsecP : Continuous fun w : Phase => m2_secF P w x.1 :=
        (m2_secF_cont hPdc).comp (f := fun w : Phase => (w, x.1))
          (continuous_id.prodMk continuous_const)
      have hsecK : Continuous fun w : Phase => m2_secL K w x.2 :=
        (m2_secL_cont hKdc).comp (f := fun w : Phase => (w, x.2))
          (continuous_id.prodMk continuous_const)
      have hc1 : Continuous fun w : Phase =>
          K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) :=
        (hcont_w_K x).smul (hsecP.clm_comp continuous_const)
      have hc2 : Continuous fun w : Phase =>
          P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) :=
        (hcont_w_P x).smul (hsecK.clm_comp continuous_const)
      exact (hc1.add hc2).aestronglyMeasurable
    have hbound : ∀ᵐ w ∂μ, ∀ y ∈ (Set.univ : Set (Phase × Phase)),
        ‖F2' y w‖ ≤ CK * DP + B0 * DK := by
      refine ae_of_all _ fun w y _ => ?_
      have hA' : ‖(m2_secF P w y.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ DP := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secF P w y.1‖ * ‖(ContinuousLinearMap.fst ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ DP * 1 :=
              mul_le_mul (m2_secF_norm_le hPbd w y.1) m2_fst_clm_norm_le
                (norm_nonneg _) hDP0
          _ = DP := mul_one DP
      have hB' : ‖(m2_secL K w y.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ DK := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secL K w y.2‖ * ‖(ContinuousLinearMap.snd ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ DK * 1 :=
              mul_le_mul (m2_secL_norm_le hKbd w y.2) m2_snd_clm_norm_le
                (norm_nonneg _) hDK0
          _ = DK := mul_one DK
      unfold F2'
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |K w y.2| * ‖(m2_secF P w y.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ CK * DP :=
        mul_le_mul (hKb w y.2) hA' (norm_nonneg _) hCK0
      have h2 : |P y.1 w| * ‖(m2_secL K w y.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ B0 * DK :=
        mul_le_mul (hPb y.1 w) hB' (norm_nonneg _) hB00
      linarith
    have hdiff : ∀ᵐ w ∂μ, ∀ y ∈ (Set.univ : Set (Phase × Phase)),
        HasFDerivAt (fun y : Phase × Phase => P y.1 w * K w y.2) (F2' y w) y := by
      refine ae_of_all _ fun w y _ => ?_
      have h1 : HasFDerivAt (fun y : Phase × Phase => P y.1 w)
          ((m2_secF P w y.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) y :=
        (m2_hasFDerivAt_fst_slot hPd w y.1).comp y hasFDerivAt_fst
      have h2 : HasFDerivAt (fun y : Phase × Phase => K w y.2)
          ((m2_secL K w y.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) y :=
        (m2_hasFDerivAt_snd_slot hKd w y.2).comp y hasFDerivAt_snd
      have := h1.mul h2
      convert this using 1
      unfold F2'
      abel
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun (y : Phase × Phase) (w : Phase) => P y.1 w * K w y.2)
      (F' := F2') (bound := fun _ : Phase => CK * DP + B0 * DK) Filter.univ_mem
      (Filter.Eventually.of_forall fun y =>
        ((hcont_w_P y).mul (hcont_w_K y)).aestronglyMeasurable)
      (hint x) hF'meas hbound (integrable_const _) hdiff
  have hcomb := (hP1.add hC1).add hC2
  have hfun : (fun y : Phase × Phase => bi_Gk μ (fun _ => K) (fun _ => P) 0 y.1 y.2) =
      fun y : Phase × Phase =>
        -(K y.1 y.2 + K y.2 y.1) +
          (∫ w : Phase, K w y.1 * P w y.2 ∂μ) +
          (∫ w : Phase, P y.1 w * K w y.2 ∂μ) := by
    funext y
    exact m2_biGk_single_eq μ K P y
  have hfun2 : (fun y : Phase × Phase =>
        -(K y.1 y.2 + K y.2 y.1) +
          (∫ w : Phase, K w y.1 * P w y.2 ∂μ) +
          (∫ w : Phase, P y.1 w * K w y.2 ∂μ)) =
      fun y : Phase × Phase =>
        -(K y.1 y.2 + K y.2 y.1) +
          (∫ w : Phase, K w y.1 * P w y.2 ∂μ) +
          (∫ w : Phase, P y.1 w * K w y.2 ∂μ) := rfl
  rw [hfun]
  have hderiv_eq : m2_DbiGk μ K P x =
      (-(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
          (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw) +
        ∫ w : Phase, F1' x w ∂μ) + ∫ w : Phase, F2' x w ∂μ := rfl
  rw [hderiv_eq]
  exact hcomb

lemma m2_integral_norm_le_const {μ : Measure Phase} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {f : Phase → E} (hcont : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ w, ‖f w‖ ≤ C) :
    ∫ w, ‖f w‖ ∂μ ≤ C := by
  have hint : Integrable (fun w => ‖f w‖) μ := by
    refine Integrable.mono' (integrable_const C) hcont.norm.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hf w
  calc ∫ w, ‖f w‖ ∂μ ≤ ∫ _ : Phase, C ∂μ :=
        integral_mono_ae hint (integrable_const C) (ae_of_all _ fun w => hf w)
    _ = C := by
        rw [integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 790000 in
lemma m2_DbiGk_norm_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K P : Phase → Phase → ℝ} {CK B0 DK DP G H CL CR : ℝ}
    (hCK0 : 0 ≤ CK) (hB00 : 0 ≤ B0) (hDK0 : 0 ≤ DK) (hDP0 : 0 ≤ DP)
    (hG0 : 0 ≤ G) (hH0 : 0 ≤ H) (hCL0 : 0 ≤ CL) (hCR0 : 0 ≤ CR)
    (hKc : Continuous fun p : Phase × Phase => K p.1 p.2)
    (hPc : Continuous fun p : Phase × Phase => P p.1 p.2)
    (hKdc : Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p)
    (hPdc : Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) p)
    (hKb : ∀ z z', |K z z'| ≤ CK) (hPb : ∀ z z', |P z z'| ≤ B0)
    (hG : ∀ z z', |P z z'| ≤ G)
    (hH : ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) x‖ ≤ H)
    (hKbd : ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x‖ ≤ DK)
    (hCL : ∀ z : Phase, ∫ w : Phase, ‖m2_secL K w z‖ ∂μ ≤ CL)
    (hCR : ∀ z : Phase, ∫ w : Phase, |K w z| ∂μ ≤ CR)
    (x : Phase × Phase) :
    ‖m2_DbiGk μ K P x‖ ≤ 2 * DK + 2 * (G * CL + CR * H) := by
  have hcont_w_K1 : Continuous fun w : Phase => K w x.1 :=
    hKc.comp (f := fun w : Phase => (w, x.1))
      (continuous_id.prodMk continuous_const)
  have hcont_w_K2 : Continuous fun w : Phase => K w x.2 :=
    hKc.comp (f := fun w : Phase => (w, x.2))
      (continuous_id.prodMk continuous_const)
  have hcont_w_P1 : Continuous fun w : Phase => P w x.2 :=
    hPc.comp (f := fun w : Phase => (w, x.2))
      (continuous_id.prodMk continuous_const)
  have hcont_w_P2 : Continuous fun w : Phase => P x.1 w :=
    hPc.comp (f := fun w : Phase => (x.1, w))
      (continuous_const.prodMk continuous_id)
  have hsecK1 : Continuous fun w : Phase => m2_secL K w x.1 :=
    (m2_secL_cont hKdc).comp (f := fun w : Phase => (w, x.1))
      (continuous_id.prodMk continuous_const)
  have hsecK2 : Continuous fun w : Phase => m2_secL K w x.2 :=
    (m2_secL_cont hKdc).comp (f := fun w : Phase => (w, x.2))
      (continuous_id.prodMk continuous_const)
  have hisec1 : Integrable (fun w : Phase => ‖m2_secL K w x.1‖) μ := by
    refine Integrable.mono' (integrable_const DK) hsecK1.norm.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact m2_secL_norm_le hKbd w x.1
  have hisec2 : Integrable (fun w : Phase => ‖m2_secL K w x.2‖) μ := by
    refine Integrable.mono' (integrable_const DK) hsecK2.norm.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact m2_secL_norm_le hKbd w x.2
  have hiK1 : Integrable (fun w : Phase => |K w x.1|) μ := by
    refine Integrable.mono' (integrable_const CK) hcont_w_K1.abs.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hKb w x.1
  have hiK2 : Integrable (fun w : Phase => |K w x.2|) μ := by
    refine Integrable.mono' (integrable_const CK) hcont_w_K2.abs.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hKb w x.2
  -- first integral bound
  have hInt1 : ‖∫ w : Phase,
        (P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)))
        ∂μ‖ ≤ G * CL + CR * H := by
    have hdom : Integrable (fun w : Phase =>
        G * ‖m2_secL K w x.1‖ + H * |K w x.1|) μ :=
      (hisec1.const_mul G).add (hiK1.const_mul H)
    have hstep : ‖∫ w : Phase,
        (P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)))
        ∂μ‖ ≤ ∫ w : Phase, (G * ‖m2_secL K w x.1‖ + H * |K w x.1|) ∂μ := by
      refine norm_integral_le_of_norm_le (μ := μ) hdom (ae_of_all _ fun w => ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hp : |P w x.2| ≤ G := hG w x.2
      have hBnorm : ‖(m2_secL P w x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ H := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secL P w x.2‖ * ‖(ContinuousLinearMap.snd ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ H * 1 :=
              mul_le_mul (m2_secL_norm_le hH w x.2) m2_snd_clm_norm_le
                (norm_nonneg _) hH0
          _ = H := mul_one H
      have hleA : ‖(m2_secL K w x.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ ‖m2_secL K w x.1‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secL K w x.1‖ * ‖(ContinuousLinearMap.fst ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ ‖m2_secL K w x.1‖ * 1 :=
              mul_le_mul_of_nonneg_left m2_fst_clm_norm_le (norm_nonneg _)
          _ = ‖m2_secL K w x.1‖ := mul_one _
      have h1' : |P w x.2| * ‖(m2_secL K w x.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ G * ‖m2_secL K w x.1‖ :=
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hleA hG0)
      have h2' : |K w x.1| * ‖(m2_secL P w x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ H * |K w x.1| := by
        calc |K w x.1| * ‖(m2_secL P w x.2).comp
              (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ |K w x.1| * H :=
              mul_le_mul_of_nonneg_left hBnorm (abs_nonneg _)
          _ = H * |K w x.1| := mul_comm _ _
      linarith
    have hcalc : ∫ w : Phase, (G * ‖m2_secL K w x.1‖ + H * |K w x.1|) ∂μ
        = G * (∫ w : Phase, ‖m2_secL K w x.1‖ ∂μ) + H * (∫ w : Phase, |K w x.1| ∂μ) := by
      rw [integral_add (hisec1.const_mul G) (hiK1.const_mul H),
        integral_const_mul, integral_const_mul]
    have hle : G * (∫ w : Phase, ‖m2_secL K w x.1‖ ∂μ) +
        H * (∫ w : Phase, |K w x.1| ∂μ) ≤ G * CL + CR * H := by
      have h1' := mul_le_mul_of_nonneg_left (hCL x.1) hG0
      have h2' := mul_le_mul_of_nonneg_left (hCR x.1) hH0
      have hcomm : H * CR = CR * H := mul_comm _ _
      linarith
    exact hstep.trans (by rw [hcalc]; exact hle)
  -- second integral bound
  have hInt2 : ‖∫ w : Phase,
        (K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)))
        ∂μ‖ ≤ G * CL + CR * H := by
    have hdom : Integrable (fun w : Phase =>
        H * |K w x.2| + G * ‖m2_secL K w x.2‖) μ :=
      (hiK2.const_mul H).add (hisec2.const_mul G)
    have hstep : ‖∫ w : Phase,
        (K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)))
        ∂μ‖ ≤ ∫ w : Phase, (H * |K w x.2| + G * ‖m2_secL K w x.2‖) ∂μ := by
      refine norm_integral_le_of_norm_le (μ := μ) hdom (ae_of_all _ fun w => ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hAcont : Continuous fun w : Phase => m2_secF P w x.1 :=
        (m2_secF_cont hPdc).comp (f := fun w : Phase => (w, x.1))
          (continuous_id.prodMk continuous_const)
      have hFnorm : ‖(m2_secF P w x.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ H := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secF P w x.1‖ * ‖(ContinuousLinearMap.fst ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ H * 1 :=
              mul_le_mul (m2_secF_norm_le hH w x.1) m2_fst_clm_norm_le
                (norm_nonneg _) hH0
          _ = H := mul_one H
      have hleB : ‖(m2_secL K w x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ ‖m2_secL K w x.2‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖m2_secL K w x.2‖ * ‖(ContinuousLinearMap.snd ℝ Phase Phase :
              Phase × Phase →L[ℝ] Phase)‖ ≤ ‖m2_secL K w x.2‖ * 1 :=
              mul_le_mul_of_nonneg_left m2_snd_clm_norm_le (norm_nonneg _)
          _ = ‖m2_secL K w x.2‖ := mul_one _
      have h1' : |K w x.2| * ‖(m2_secF P w x.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ H * |K w x.2| := by
        calc |K w x.2| * ‖(m2_secF P w x.1).comp
              (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ |K w x.2| * H :=
              mul_le_mul_of_nonneg_left hFnorm (abs_nonneg _)
          _ = H * |K w x.2| := mul_comm _ _
      have h2' : |P x.1 w| * ‖(m2_secL K w x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ G * ‖m2_secL K w x.2‖ :=
        (mul_le_mul_of_nonneg_right (hG x.1 w) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hleB hG0)
      linarith
    have hcalc : ∫ w : Phase, (H * |K w x.2| + G * ‖m2_secL K w x.2‖) ∂μ
        = H * (∫ w : Phase, |K w x.2| ∂μ) + G * (∫ w : Phase, ‖m2_secL K w x.2‖ ∂μ) := by
      rw [integral_add (hiK2.const_mul H) (hisec2.const_mul G),
        integral_const_mul, integral_const_mul]
    have hle : H * (∫ w : Phase, |K w x.2| ∂μ) +
        G * (∫ w : Phase, ‖m2_secL K w x.2‖ ∂μ) ≤ G * CL + CR * H := by
      have h1' := mul_le_mul_of_nonneg_left (hCR x.2) hH0
      have h2' := mul_le_mul_of_nonneg_left (hCL x.2) hG0
      have hcomm : H * CR = CR * H := mul_comm _ _
      linarith
    exact hstep.trans (by rw [hcalc]; exact hle)
  -- algebraic part
  have hKpart : ‖-(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
        (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw)‖ ≤
      2 * DK := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have hsw : ‖(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp
        kp11Sw‖ ≤ DK := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)‖ * ‖kp11Sw‖
            ≤ DK * 1 := mul_le_mul (hKbd (x.2, x.1)) kp11_Sw_norm (norm_nonneg _) hDK0
        _ = DK := mul_one DK
    linarith [hKbd x, hsw]
  have hDbi_eq : m2_DbiGk μ K P x =
      -(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
          (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw) +
        (∫ w : Phase,
          P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
          ∂μ) +
        (∫ w : Phase,
          K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
          ∂μ) := rfl
  rw [hDbi_eq]
  calc ‖-(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
        (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw) +
      (∫ w : Phase,
        P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
        K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
        ∂μ) +
      (∫ w : Phase,
        K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
        P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
        ∂μ)‖
      ≤ ‖-(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
          (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw) +
        (∫ w : Phase,
          P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
          ∂μ)‖ +
        ‖∫ w : Phase,
          K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
          ∂μ‖ := by
        -- triangle inequality, with the first two terms grouped
        simpa [add_assoc] using norm_add_le
          (-(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
            (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw) +
            (∫ w : Phase,
              P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
              K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
              ∂μ))
          (∫ w : Phase,
            K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
            P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
            ∂μ)
    _ ≤ (‖-(fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) x +
          (fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) (x.2, x.1)).comp kp11Sw)‖ +
        ‖∫ w : Phase,
          P w x.2 • ((m2_secL K w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          K w x.1 • ((m2_secL P w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
          ∂μ‖) +
        ‖∫ w : Phase,
          K w x.2 • ((m2_secF P w x.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) +
          P x.1 w • ((m2_secL K w x.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))
          ∂μ‖ := by
        exact add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ (2 * DK + (G * CL + CR * H)) + (G * CL + CR * H) := by
        exact add_le_add (add_le_add hKpart hInt1) hInt2
    _ = 2 * DK + 2 * (G * CL + CR * H) := by ring

set_option maxHeartbeats 790000 in
/-- Differentiation in the phase variables of the Volterra integral of
`bi_Gk` along a family `(K u, P u)`. -/
lemma m2_fderiv_volterra {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K P : ℝ → Phase → Phase → ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
    (hPc : Continuous fun q : ℝ × (Phase × Phase) => P q.1 q.2.1 q.2.2)
    (hKd : ∀ u : ℝ, ContDiff ℝ 1 (fun q : Phase × Phase => K u q.1 q.2))
    (hPd : ∀ u : ℝ, ContDiff ℝ 1 (fun q : Phase × Phase => P u q.1 q.2))
    (hKdc : ∀ u : ℝ, Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p)
    (hPdc : ∀ u : ℝ, Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => P u q.1 q.2) p)
    {CK B0 DK DP : ℝ} (hCK0 : 0 ≤ CK) (hB00 : 0 ≤ B0) (hDK0 : 0 ≤ DK) (hDP0 : 0 ≤ DP)
    (hKb : ∀ u z z', |K u z z'| ≤ CK) (hPb : ∀ u z z', |P u z z'| ≤ B0)
    (hKbd : ∀ u (x : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) x‖ ≤ DK)
    (hPbd : ∀ u (x : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => P u q.1 q.2) x‖ ≤ DP)
    (s t : ℝ) (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => ∫ u in s..t, bi_Gk μ K P u y.1 y.2)
      (∫ u in s..t, m2_DbiGk μ (K u) (P u) x) x := by
  let f : ℝ → (Phase × Phase) → ℝ := fun u y => bi_Gk μ K P u y.1 y.2
  have hfcont : Continuous fun p : ℝ × (Phase × Phase) => f p.1 p.2 := by
    simpa only [f] using bi_Gk_cont (μ := μ) hKc hKb hPc hPb
  have hDbi : ∀ (u : ℝ) (y : Phase × Phase),
      HasFDerivAt (f u) (m2_DbiGk μ (K u) (P u) y) y := by
    intro u y
    exact m2_biGk_hasFDerivAt (μ := μ) (K := K u) (P := P u)
      (hKd u) (hPd u) (hKdc u) (hPdc u) hCK0 hB00 hDK0 hDP0
      (hKb u) (hPb u) (hKbd u) (hPbd u) y
  have hL : ∀ (u : ℝ) (y : Phase × Phase),
      ‖m2_DbiGk μ (K u) (P u) y‖ ≤ 2 * DK + 2 * (B0 * DK + CK * DP) := by
    intro u y
    have hCL : ∀ z : Phase, ∫ w : Phase, ‖m2_secL (K u) w z‖ ∂μ ≤ DK := by
      intro z
      refine m2_integral_norm_le_const (μ := μ) ?_ hDK0 ?_
      · exact (m2_secL_cont (hKdc u)).comp (f := fun w : Phase => (w, z))
          (continuous_id.prodMk continuous_const)
      · intro w
        exact m2_secL_norm_le (hKbd u) w z
    have hCR : ∀ z : Phase, ∫ w : Phase, |K u w z| ∂μ ≤ CK := by
      intro z
      have h := m2_integral_norm_le_const (μ := μ) (f := fun w : Phase => K u w z)
        ((hKd u).continuous.comp (f := fun w : Phase => (w, z))
          (continuous_id.prodMk continuous_const)) hCK0 (fun w => hKb u w z)
      simpa only [Real.norm_eq_abs] using h
    have h0 := m2_DbiGk_norm_bound (μ := μ) (K := K u) (P := P u)
      hCK0 hB00 hDK0 hDP0 hB00 hDP0 hDK0 hCK0
      (hKd u).continuous (hPd u).continuous (hKdc u) (hPdc u)
      (hKb u) (hPb u) (hPb u) (hPbd u) (hKbd u) hCL hCR y
    simpa only using h0
  have hmeasD : Measurable (fun p : ℝ × (Phase × Phase) =>
      fderiv ℝ (f p.1) p.2) :=
    measurable_fderiv_with_param (𝕜 := ℝ) hfcont
  have hF'_meas : AEStronglyMeasurable (fun u : ℝ => fderiv ℝ (f u) x)
      (volume.restrict (Set.uIoc s t)) :=
    (hmeasD.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hcont_y : ∀ y : Phase × Phase, Continuous fun u : ℝ => f u y := fun y =>
    hfcont.comp (f := fun u : ℝ => (u, y)) (continuous_id.prodMk continuous_const)
  have hcont_u : Continuous fun u : ℝ => f u x :=
    hfcont.comp (f := fun u : ℝ => (u, x)) (continuous_id.prodMk continuous_const)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume)
    (H := Phase × Phase) (F := fun (y : Phase × Phase) (u : ℝ) => f u y)
    (F' := fun (y : Phase × Phase) (u : ℝ) => fderiv ℝ (f u) y)
    (a := s) (b := t) (bound := fun _ : ℝ => 2 * DK + 2 * (B0 * DK + CK * DP))
    (x₀ := x) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hcont_y y).aestronglyMeasurable)
    (hcont_u.intervalIntegrable s t)
    hF'_meas
    (ae_of_all _ fun u y _ => by
      have h := (hDbi u y).fderiv
      rw [h]
      exact hL u y)
    intervalIntegrable_const
    (ae_of_all _ fun u y _ => (hDbi u y).differentiableAt.hasFDerivAt)
  have hint_eq : (∫ u in s..t, fderiv ℝ (f u) x) =
      ∫ u in s..t, m2_DbiGk μ (K u) (P u) x := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact (hDbi u x).fderiv
  rw [hint_eq] at hmain
  exact hmain

end RieszChaos.ProofsB.M6

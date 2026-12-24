module

public import RieszChaos.Proofs.KernelP10

/-!
# The kernel of `P_R` (step 2, analytic part): bounds, joint continuity, symmetry,
and `C¹` / differentiability properties of the composed kernel `kp10P`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Uniform bound of `kpC` for times in `[-R,R]`. -/
lemma kp10_kpC_bdd_R (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ z z' : Phase,
      |kpC hK Tx t s z z'| ≤ B := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM (-R) R
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hI : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith)
  refine ⟨CK * (2 * R) + (Bk * (2 * R)) * (2 * R), by positivity, fun t ht s hs z z' => ?_⟩
  have hu : uIcc s t ⊆ Icc (-R) R := uIcc_subset_Icc hs ht
  have hBk' : ∀ r ∈ uIcc s t, ∀ r' ∈ uIcc s t, ∀ z w : Phase, |kpB hK Tx r r' z w| ≤ Bk :=
    fun r hr r' hr' z w => hBk r (by rw [hI]; exact hu hr) r' (by rw [hI]; exact hu hr') z w
  have hts : |t - s| ≤ 2 * R := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have h1 : |∫ r in s..t, Kx r z z'| ≤ CK * (2 * R) := by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => by rw [Real.norm_eq_abs]; exact hCK r z z')).trans
      (mul_le_mul_of_nonneg_left hts hCK0)
  have h2 : |∫ r in s..t, kp9I hK Tx s z r z'| ≤ (Bk * (2 * R)) * (2 * R) := by
    have hBt : |t - s| ≤ 2 * R := hts
    have hint : |∫ r in s..t, kp9I hK Tx s z r z'| ≤ (Bk * |t - s|) * |t - s| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr => by
          rw [Real.norm_eq_abs]
          exact kp9I_bound hK hTc hM hBk0 hBk' (uIoc_subset_uIcc hr) z z')
    exact hint.trans (mul_le_mul (mul_le_mul_of_nonneg_left hBt hBk0) hBt (abs_nonneg _)
      (mul_nonneg hBk0 (by linarith [abs_nonneg (t - s)])))
  show |-(∫ r in s..t, Kx r z z') + ∫ r in s..t, kp9I hK Tx s z r z'| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-- `w ↦ kpC t s w z` is continuous. -/
lemma kp10_w_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z : Phase) :
    Continuous (fun w => kpC hK Tx t s w z) :=
  (kp10_kpC_cont hK hTc hM t s).comp (f := fun w : Phase => (w, z)) (by fun_prop)

/-- Joint continuity of the composed kernel in `(s,t,z,z')`. -/
lemma kp10_I_cont_joint (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      ∫ w, kpC hK Tx q.1.2 q.1.1 w q.2.1 * kpC hK Tx q.1.2 q.1.1 w q.2.2 ∂μ) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  set R : ℝ := |q0.1.1| + |q0.1.2| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  have hl1 : -R < q0.1.1 := by linarith [neg_abs_le q0.1.1, abs_nonneg q0.1.2, hRdef]
  have hu1 : q0.1.1 < R := by linarith [le_abs_self q0.1.1, abs_nonneg q0.1.2, hRdef]
  have hl2 : -R < q0.1.2 := by linarith [neg_abs_le q0.1.2, abs_nonneg q0.1.1, hRdef]
  have hu2 : q0.1.2 < R := by linarith [le_abs_self q0.1.2, abs_nonneg q0.1.1, hRdef]
  have hc1 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.1) := by fun_prop
  have hc2 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.2) := by fun_prop
  have hs1 : ∀ᶠ q in 𝓝 q0, q.1.1 ∈ Icc (-R) R :=
    hc1.continuousAt.eventually_mem (Icc_mem_nhds hl1 hu1)
  have ht1 : ∀ᶠ q in 𝓝 q0, q.1.2 ∈ Icc (-R) R :=
    hc2.continuousAt.eventually_mem (Icc_mem_nhds hl2 hu2)
  refine continuousAt_of_dominated (bound := fun _ => B * B) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hs1] with q _
    exact ((kp10_w_cont hK hTc hM _ _ _).mul (kp10_w_cont hK hTc hM _ _ _)).aestronglyMeasurable
  · filter_upwards [hs1, ht1] with q hq1 hq2
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _ hq2 _ hq1 _ _) (hB _ hq2 _ hq1 _ _) (abs_nonneg _) hB0
  · refine ae_of_all _ fun w => ?_
    exact (((kpC_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
        (q.1.2, q.1.1, w, q.2.1)) (by fun_prop)).mul
      ((kpC_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
        (q.1.2, q.1.1, w, q.2.2)) (by fun_prop))).continuousAt

/-- The kernel `kp10P` is jointly continuous in `(s,t,z,z')`. -/
lemma kp10_joint_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) => kp10P hK Tx q.1.1 q.1.2 q.2.1 q.2.2) := by
  have h1 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      kpC hK Tx q.1.2 q.1.1 q.2.1 q.2.2) :=
    (kpC_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
      (q.1.2, q.1.1, q.2.1, q.2.2)) (by fun_prop)
  have h2 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      kpC hK Tx q.1.2 q.1.1 q.2.2 q.2.1) :=
    (kpC_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
      (q.1.2, q.1.1, q.2.2, q.2.1)) (by fun_prop)
  unfold kp10P
  exact (((h1.add h2).add (kp10_I_cont_joint hK hTc hM)).neg)

/-- Symmetry of the kernel `kp10P` in the phase variables. -/
lemma kp10_symm (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (s t : ℝ)
    (z z' : Phase) : kp10P hK Tx s t z z' = kp10P hK Tx s t z' z := by
  unfold kp10P
  have h : ∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ
      = ∫ w, kpC hK Tx t s w z' * kpC hK Tx t s w z ∂μ :=
    MeasureTheory.integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
  rw [h]
  ring

/-- Uniform bound of the kernel `kp10P` for times in `[-R,R]`. -/
lemma kp10_bdd_R (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, ∀ z z' : Phase,
      |kp10P hK Tx s t z z'| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR
  refine ⟨B + B + B * B, by positivity, fun s hs t ht z z' => ?_⟩
  have hI : |∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ| ≤ B * B := by
    rw [← Real.norm_eq_abs]
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun w => kpC hK Tx t s w z * kpC hK Tx t s w z') (C := B * B)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB t ht s hs w z) (hB t ht s hs w z') (abs_nonneg _) hB0)
    simpa [measure_univ] using h
  unfold kp10P
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (hB t ht s hs z z') (hB t ht s hs z' z)))
    hI).trans ?_
  linarith

/-! ### `C¹` regularity of the integral term in the phase variables -/

/-- The derivative of `y ↦ (w, y.1)`. -/
noncomputable def kp11A1 : (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  (0 : (Phase × Phase) →L[ℝ] Phase).prod (ContinuousLinearMap.fst ℝ Phase Phase)

/-- The derivative of `y ↦ (w, y.2)`. -/
noncomputable def kp11A2 : (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  (0 : (Phase × Phase) →L[ℝ] Phase).prod (ContinuousLinearMap.snd ℝ Phase Phase)

lemma kp11_A1_norm : ‖kp11A1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have e : kp11A1 v = (0, v.1) := rfl
  rw [one_mul, e, Prod.norm_def]
  exact max_le (by simpa using norm_nonneg v) (norm_fst_le v)

lemma kp11_A2_norm : ‖kp11A2‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have e : kp11A2 v = (0, v.2) := rfl
  rw [one_mul, e, Prod.norm_def]
  exact max_le (by simpa using norm_nonneg v) (norm_snd_le v)

/-- The derivative of `y ↦ h (w, y.1) * h (w, y.2)` as a function of `w` and `y`. -/
noncomputable def kp11D (h : Phase × Phase → ℝ) (w : Phase) (x : Phase × Phase) :
    (Phase × Phase) →L[ℝ] ℝ :=
  h (w, x.1) • (fderiv ℝ h (w, x.2)).comp kp11A2 + h (w, x.2) • (fderiv ℝ h (w, x.1)).comp kp11A1

lemma kp11_hasFDerivAt_fst {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) (w : Phase)
    (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => h (w, y.1)) ((fderiv ℝ h (w, x.1)).comp kp11A1) x := by
  have h1 : HasFDerivAt (fun y : Phase × Phase => (w, y.1)) kp11A1 x :=
    (hasFDerivAt_const w x).prodMk (hasFDerivAt_fst)
  have h2 : HasFDerivAt h (fderiv ℝ h (w, x.1)) (w, x.1) :=
    ((hh.differentiable one_ne_zero) _).hasFDerivAt
  exact h2.comp x h1

lemma kp11_hasFDerivAt_snd {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) (w : Phase)
    (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => h (w, y.2)) ((fderiv ℝ h (w, x.2)).comp kp11A2) x := by
  have h1 : HasFDerivAt (fun y : Phase × Phase => (w, y.2)) kp11A2 x :=
    (hasFDerivAt_const w x).prodMk (hasFDerivAt_snd)
  have h2 : HasFDerivAt h (fderiv ℝ h (w, x.2)) (w, x.2) :=
    ((hh.differentiable one_ne_zero) _).hasFDerivAt
  exact h2.comp x h1

lemma kp11_hasFDerivAt_G {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) (w : Phase)
    (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => h (w, y.1) * h (w, y.2)) (kp11D h w x) x :=
  (kp11_hasFDerivAt_fst hh w x).mul (kp11_hasFDerivAt_snd hh w x)

lemma kp11_D_norm {h : Phase × Phase → ℝ} {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hB : ∀ y, |h y| ≤ B) (hC : ∀ y, ‖fderiv ℝ h y‖ ≤ C) (w : Phase) (x : Phase × Phase) :
    ‖kp11D h w x‖ ≤ 2 * B * C := by
  unfold kp11D
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hc1 : ‖(fderiv ℝ h (w, x.2)).comp kp11A2‖ ≤ C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hC _) kp11_A2_norm (norm_nonneg _) hC0).trans (mul_one C).le)
  have hc2 : ‖(fderiv ℝ h (w, x.1)).comp kp11A1‖ ≤ C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hC _) kp11_A1_norm (norm_nonneg _) hC0).trans (mul_one C).le)
  have e1 := mul_le_mul (hB (w, x.1)) hc1 (norm_nonneg _) hB0
  have e2 := mul_le_mul (hB (w, x.2)) hc2 (norm_nonneg _) hB0
  nlinarith [e1, e2]

lemma kp11_D_cont_w {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) (y : Phase × Phase) :
    Continuous (fun w : Phase => kp11D h w y) := by
  unfold kp11D
  have c1 : Continuous (fun w : Phase => (w, y.1)) := by fun_prop
  have c2 : Continuous (fun w : Phase => (w, y.2)) := by fun_prop
  have hf := hh.continuous_fderiv one_ne_zero
  have hc := hh.continuous
  exact (((hc.comp c1).smul ((hf.comp c2).clm_comp continuous_const)).add
    ((hc.comp c2).smul ((hf.comp c1).clm_comp continuous_const)))

lemma kp11_D_cont_y {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) (w : Phase) :
    Continuous (fun y : Phase × Phase => kp11D h w y) := by
  unfold kp11D
  have hf := hh.continuous_fderiv one_ne_zero
  have hc := hh.continuous
  have c1 : Continuous (fun y : Phase × Phase => (w, y.1)) := by fun_prop
  have c2 : Continuous (fun y : Phase × Phase => (w, y.2)) := by fun_prop
  exact (((hc.comp c1).smul ((hf.comp c2).clm_comp continuous_const)).add
    ((hc.comp c2).smul ((hf.comp c1).clm_comp continuous_const)))

/-- Differentiability of the integral term `J(y) = ∫ h(w,y.1) h(w,y.2) dμ`. -/
lemma kp11_J_hasFDerivAt {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) {B C : ℝ}
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ y, |h y| ≤ B) (hC : ∀ y, ‖fderiv ℝ h y‖ ≤ C)
    (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => ∫ w, h (w, y.1) * h (w, y.2) ∂μ)
      (∫ w, kp11D h w x ∂μ) x := by
  have hcont : ∀ y : Phase × Phase, Continuous (fun w => h (w, y.1) * h (w, y.2)) := fun y =>
    ((hh.continuous.comp (by fun_prop : Continuous fun w : Phase => (w, y.1))).mul
      (hh.continuous.comp (by fun_prop : Continuous fun w : Phase => (w, y.2))))
  have hbd : ∀ w, ‖h (w, x.1) * h (w, x.2)‖ ≤ B * B := fun w => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y w => kp11D h w y)
    (bound := fun _ => 2 * B * C) (s := univ) univ_mem
    (Filter.Eventually.of_forall fun y => (hcont y).aestronglyMeasurable)
    (Integrable.of_bound (hcont x).aestronglyMeasurable (B * B) (ae_of_all _ hbd))
    (kp11_D_cont_w hh x).aestronglyMeasurable
    (ae_of_all _ fun w y _ => kp11_D_norm hB0 hC0 hB hC w y)
    (integrable_const (2 * B * C))
    (ae_of_all _ fun w y _ => kp11_hasFDerivAt_G hh w y)

lemma kp11_J_fderiv_cont {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) {B C : ℝ}
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ y, |h y| ≤ B) (hC : ∀ y, ‖fderiv ℝ h y‖ ≤ C) :
    Continuous (fun y : Phase × Phase => ∫ w, kp11D h w y ∂μ) :=
  continuous_of_dominated (fun y => (kp11_D_cont_w hh y).aestronglyMeasurable)
    (fun y => ae_of_all _ fun w => kp11_D_norm hB0 hC0 hB hC w y)
    (integrable_const (2 * B * C)) (ae_of_all _ fun w => kp11_D_cont_y hh w)

/-- The integral term `J(y) = ∫ h(w,y.1) h(w,y.2) dμ` is `C¹`. -/
lemma kp11_J_contDiff {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) {B C : ℝ}
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ y, |h y| ≤ B) (hC : ∀ y, ‖fderiv ℝ h y‖ ≤ C) :
    ContDiff ℝ 1 (fun y : Phase × Phase => ∫ w, h (w, y.1) * h (w, y.2) ∂μ) := by
  rw [contDiff_one_iff_fderiv]
  have hd : ∀ y : Phase × Phase, HasFDerivAt (fun y : Phase × Phase => ∫ w, h (w, y.1) * h (w, y.2) ∂μ)
      (∫ w, kp11D h w y ∂μ) y := fun y => kp11_J_hasFDerivAt hh hB0 hC0 hB hC y
  refine ⟨fun y => (hd y).differentiableAt, ?_⟩
  have : fderiv ℝ (fun y : Phase × Phase => ∫ w, h (w, y.1) * h (w, y.2) ∂μ)
      = fun y => ∫ w, kp11D h w y ∂μ := funext fun y => (hd y).fderiv
  rw [this]
  exact kp11_J_fderiv_cont hh hB0 hC0 hB hC

/-- The swap map `p ↦ (p.2, p.1)` as a continuous linear map. -/
noncomputable def kp11Sw : (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  (ContinuousLinearMap.snd ℝ Phase Phase).prod (ContinuousLinearMap.fst ℝ Phase Phase)

lemma kp11_Sw_norm : ‖kp11Sw‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have e : kp11Sw v = (v.2, v.1) := rfl
  rw [one_mul, e, Prod.norm_def]
  exact max_le (norm_snd_le v) (norm_fst_le v)

lemma kp11_comp_le {L : (Phase × Phase) →L[ℝ] (Phase × Phase)} (hL : ‖L‖ ≤ 1)
    (f : (Phase × Phase) →L[ℝ] ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ‖f‖ ≤ C) :
    ‖f.comp L‖ ≤ C :=
  le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (by simpa using mul_le_mul hC hL (norm_nonneg _) hC0)

/-- Uniform norm bound on the phase derivative of the composed kernel
`p ↦ -(h p + h (p.2,p.1) + ∫ h(w,p.1) h(w,p.2))`. -/
lemma kp11_fderiv_gen {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) {B C : ℝ}
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ y, |h y| ≤ B) (hC : ∀ y, ‖fderiv ℝ h y‖ ≤ C)
    (x : Phase × Phase) :
    ‖fderiv ℝ (fun p : Phase × Phase => -(h p + h (p.2, p.1)
      + ∫ w, h (w, p.1) * h (w, p.2) ∂μ)) x‖ ≤ C + C + 2 * B * C := by
  have hA : HasFDerivAt h (fderiv ℝ h x) x := ((hh.differentiable one_ne_zero) x).hasFDerivAt
  have h1 : HasFDerivAt (fun p : Phase × Phase => (p.2, p.1)) kp11Sw x :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hS : HasFDerivAt (fun p : Phase × Phase => h (p.2, p.1))
      ((fderiv ℝ h (x.2, x.1)).comp kp11Sw) x :=
    ((hh.differentiable one_ne_zero (x.2, x.1)).hasFDerivAt).comp x h1
  have hJ := kp11_J_hasFDerivAt (μ := μ) hh hB0 hC0 hB hC x
  have H : HasFDerivAt (fun p : Phase × Phase => -(h p + h (p.2, p.1)
      + ∫ w, h (w, p.1) * h (w, p.2) ∂μ))
      (-(fderiv ℝ h x + (fderiv ℝ h (x.2, x.1)).comp kp11Sw + ∫ w, kp11D h w x ∂μ)) x :=
    ((hA.add hS).add hJ).neg
  rw [H.fderiv, norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hC x) (kp11_comp_le kp11_Sw_norm _ hC0 (hC _)))) ?_)
  have hI := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => kp11D h w x)
    (C := 2 * B * C) (ae_of_all _ fun w => kp11_D_norm hB0 hC0 hB hC w x)
  simpa using hI

/-- The composed kernel `kp10P` is `C¹` in the phase variables. -/
lemma kp11_kp10P_contDiff (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) :
    ContDiff ℝ 1 (fun p : Phase × Phase => kp10P hK Tx s t p.1 p.2) := by
  have hh : ContDiff ℝ 1 (fun q : Phase × Phase => kpC hK Tx t s q.1 q.2) :=
    kpC_contDiff hK hTc hM t s
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t s
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  obtain ⟨C, hC0, hC⟩ := kpC_fderiv_bound hK hTc hM (R := |t| + |s|) (by positivity)
  have hCall : ∀ y : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => kpC hK Tx t s q.1 q.2) y‖
      ≤ C := fun y =>
    hC t ⟨by linarith [neg_abs_le t, abs_nonneg s], by linarith [le_abs_self t, abs_nonneg s]⟩
      s ⟨by linarith [neg_abs_le s, abs_nonneg t], by linarith [le_abs_self s, abs_nonneg t]⟩ y
  have hJ := kp11_J_contDiff (μ := μ) hh hB0 hC0 (fun y => hB y.1 y.2) hCall
  have hS : ContDiff ℝ 1 (fun p : Phase × Phase => kpC hK Tx t s p.2 p.1) :=
    hh.comp (contDiff_snd.prodMk contDiff_fst)
  exact ((hh.add hS).add hJ).neg

/-- Uniform bound on the phase derivative of `kp10P` for times in `[-R,R]`. -/
lemma kp11_kp10P_fderiv_bdd (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => kp10P hK Tx s t p.1 p.2) x‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR
  obtain ⟨C, hC0, hC⟩ := kpC_fderiv_bound hK hTc hM hR
  refine ⟨C + C + 2 * B * C, by positivity, fun s hs t ht x => ?_⟩
  have hh : ContDiff ℝ 1 (fun q : Phase × Phase => kpC hK Tx t s q.1 q.2) :=
    kpC_contDiff hK hTc hM t s
  exact kp11_fderiv_gen hh hB0 hC0 (fun y => hB t ht s hs y.1 y.2)
    (fun y => hC t ht s hs y) x

/-! ### Differentiability in the initial time -/

lemma kp11_Kw_cont (hK : GlobalKernel μ Kx) (s0 : ℝ) (z0 : Phase) :
    Continuous (fun w : Phase => Kx s0 w z0) :=
  hK.cont.comp (f := fun w : Phase => (s0, w, z0)) (by fun_prop)

lemma kp11_Iw_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s0 : ℝ) (z0 : Phase) :
    Continuous (fun w : Phase => ∫ r in s0..t, kpB hK Tx r s0 w z0) := by
  have hF : Continuous (fun q : Phase × ℝ => kpB hK Tx q.2 s0 q.1 z0) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : Phase × ℝ => (q.2, s0, q.1, z0))
      (by fun_prop)
  exact kp7_cont_var (F := fun w r => kpB hK Tx r s0 w z0) hF continuous_const continuous_const

/-- Pointwise bound on the initial-time derivative factor `Kx σ w z0 - ∫ kpB`. -/
lemma kp11_dkpC_bound (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {R CK Bk : ℝ} (hCK0 : 0 ≤ CK) (hCK : ∀ ρ : ℝ, ∀ z z' : Phase, |Kx ρ z z'| ≤ CK)
    (hBk0 : 0 ≤ Bk) (hBk : ∀ r ∈ uIcc (-R) R, ∀ r' ∈ uIcc (-R) R, ∀ z w : Phase,
      |kpB hK Tx r r' z w| ≤ Bk)
    {t σ : ℝ} (htI : t ∈ Icc (-R) R) (hσ : σ ∈ Icc (-R) R) (w z0 : Phase) :
    ‖Kx σ w z0 - ∫ r in σ..t, kpB hK Tx r σ w z0‖ ≤ CK + Bk * (2 * R) := by
  have hI : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith [htI.1, htI.2, hσ.1, hσ.2])
  have hsub : uIcc σ t ⊆ Icc (-R) R := uIcc_subset_Icc hσ htI
  have hσ' : σ ∈ uIcc (-R) R := by rw [hI]; exact hσ
  have ht' : t ∈ uIcc (-R) R := by rw [hI]; exact htI
  have hr : ∀ r ∈ uIoc σ t, ‖kpB hK Tx r σ w z0‖ ≤ Bk := fun r hr' => by
    rw [Real.norm_eq_abs]
    refine hBk r ?_ σ hσ' w z0
    rw [hI]; exact hsub (uIoc_subset_uIcc hr')
  have hlen : |t - σ| ≤ 2 * R := by
    rw [abs_le]; constructor <;> linarith [htI.1, htI.2, hσ.1, hσ.2]
  have hI1 : ‖∫ r in σ..t, kpB hK Tx r σ w z0‖ ≤ Bk * (2 * R) :=
    (intervalIntegral.norm_integral_le_of_norm_le_const hr).trans
      (mul_le_mul_of_nonneg_left hlen hBk0)
  calc ‖Kx σ w z0 - ∫ r in σ..t, kpB hK Tx r σ w z0‖
      ≤ ‖Kx σ w z0‖ + ‖∫ r in σ..t, kpB hK Tx r σ w z0‖ := norm_sub_le _ _
    _ ≤ CK + Bk * (2 * R) := by
        refine add_le_add ?_ hI1
        rw [Real.norm_eq_abs]; exact hCK σ w z0

/-- Derivative in the initial time of the integral term `∫ kpC(σ,w,z) kpC(σ,w,z') dμ(w)`. -/
lemma kp11_J_hasDerivAt_s (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s0 : ℝ) (z z' : Phase) :
    HasDerivAt (fun σ => ∫ w, kpC hK Tx t σ w z * kpC hK Tx t σ w z' ∂μ)
      (∫ w, ((Kx s0 w z - ∫ r in s0..t, kpB hK Tx r s0 w z) * kpC hK Tx t s0 w z'
        + kpC hK Tx t s0 w z * (Kx s0 w z' - ∫ r in s0..t, kpB hK Tx r s0 w z')) ∂μ) s0 := by
  set R : ℝ := |t| + |s0| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hl : -R < s0 := by rw [hRdef]; linarith [neg_abs_le s0, abs_nonneg t]
  have hu : s0 < R := by rw [hRdef]; linarith [le_abs_self s0, abs_nonneg t]
  have htI : t ∈ Icc (-R) R :=
    ⟨by rw [hRdef]; linarith [neg_abs_le t, abs_nonneg s0],
      by rw [hRdef]; linarith [le_abs_self t, abs_nonneg s0]⟩
  have hs0 : s0 ∈ Icc (-R) R := ⟨hl.le, hu.le⟩
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM (-R) R
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hD : ∀ σ ∈ Icc (-R) R, ∀ w z0 : Phase,
      ‖Kx σ w z0 - ∫ r in σ..t, kpB hK Tx r σ w z0‖ ≤ CK + Bk * (2 * R) :=
    fun σ hσ w z0 => kp11_dkpC_bound hK hCK0 hCK hBk0 hBk htI hσ w z0
  have hF'bd : ∀ σ ∈ Icc (-R) R, ∀ w : Phase,
      ‖(Kx σ w z - ∫ r in σ..t, kpB hK Tx r σ w z) * kpC hK Tx t σ w z'
        + kpC hK Tx t σ w z * (Kx σ w z' - ∫ r in σ..t, kpB hK Tx r σ w z')‖
        ≤ 2 * (CK + Bk * (2 * R)) * B := by
    intro σ hσ w
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := hD σ hσ w z
    have h2 := hD σ hσ w z'
    have h3 : ‖kpC hK Tx t σ w z'‖ ≤ B := by
      rw [Real.norm_eq_abs]; exact hB t htI σ hσ w z'
    have h4 : ‖kpC hK Tx t σ w z‖ ≤ B := by
      rw [Real.norm_eq_abs]; exact hB t htI σ hσ w z
    nlinarith [norm_nonneg (kpC hK Tx t σ w z'), norm_nonneg (kpC hK Tx t σ w z),
      norm_nonneg (Kx σ w z - ∫ r in σ..t, kpB hK Tx r σ w z), norm_nonneg
        (Kx σ w z' - ∫ r in σ..t, kpB hK Tx r σ w z'),
      mul_le_mul h1 h3 (norm_nonneg _) (by positivity : (0:ℝ) ≤ CK + Bk * (2 * R)),
      mul_le_mul h4 h2 (norm_nonneg _) hB0]
  have hFint : ∀ σ : ℝ, Continuous (fun w : Phase => kpC hK Tx t σ w z * kpC hK Tx t σ w z') :=
    fun σ => (kp10_w_cont hK hTc hM t σ z).mul (kp10_w_cont hK hTc hM t σ z')
  have hF'cont : Continuous (fun w : Phase =>
      (Kx s0 w z - ∫ r in s0..t, kpB hK Tx r s0 w z) * kpC hK Tx t s0 w z'
        + kpC hK Tx t s0 w z * (Kx s0 w z' - ∫ r in s0..t, kpB hK Tx r s0 w z')) :=
    (((kp11_Kw_cont hK s0 z).sub (kp11_Iw_cont hK hTc hM t s0 z)).mul
      (kp10_w_cont hK hTc hM t s0 z')).add
      ((kp10_w_cont hK hTc hM t s0 z).mul
        ((kp11_Kw_cont hK s0 z').sub (kp11_Iw_cont hK hTc hM t s0 z')))
  have hbound : ∀ᵐ w ∂μ, ∀ σ ∈ Icc (-R) R,
      ‖(Kx σ w z - ∫ r in σ..t, kpB hK Tx r σ w z) * kpC hK Tx t σ w z'
        + kpC hK Tx t σ w z * (Kx σ w z' - ∫ r in σ..t, kpB hK Tx r σ w z')‖
        ≤ (fun _ : Phase => 2 * (CK + Bk * (2 * R)) * B) w :=
    ae_of_all _ fun w σ hσ => hF'bd σ hσ w
  have hdiff : ∀ᵐ w ∂μ, ∀ σ ∈ Icc (-R) R,
      HasDerivAt (fun σ => kpC hK Tx t σ w z * kpC hK Tx t σ w z')
        ((Kx σ w z - ∫ r in σ..t, kpB hK Tx r σ w z) * kpC hK Tx t σ w z'
          + kpC hK Tx t σ w z * (Kx σ w z' - ∫ r in σ..t, kpB hK Tx r σ w z')) σ :=
    ae_of_all _ fun w σ _ =>
      (kpC_hasDerivAt_s hK hTc hM t σ w z).mul (kpC_hasDerivAt_s hK hTc hM t σ w z')
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun σ w => kpC hK Tx t σ w z * kpC hK Tx t σ w z')
    (F' := fun σ w => (Kx σ w z - ∫ r in σ..t, kpB hK Tx r σ w z) * kpC hK Tx t σ w z'
      + kpC hK Tx t σ w z * (Kx σ w z' - ∫ r in σ..t, kpB hK Tx r σ w z'))
    (x₀ := s0) (s := Icc (-R) R) (Icc_mem_nhds hl hu)
    (Filter.Eventually.of_forall fun σ => (hFint σ).aestronglyMeasurable)
    (Integrable.of_bound (hFint s0).aestronglyMeasurable (B * B)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB t htI s0 hs0 w z) (hB t htI s0 hs0 w z') (abs_nonneg _) hB0))
    hF'cont.aestronglyMeasurable hbound (integrable_const _) hdiff
  exact hd.2

/-- The kernel `kp10P` is differentiable in the initial time `s`. -/
lemma kp11_kp10P_differentiable_s (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s0 : ℝ) (z z' : Phase) :
    DifferentiableAt ℝ (fun r => kp10P hK Tx r t z z') s0 := by
  have h := (((kpC_hasDerivAt_s hK hTc hM t s0 z z').add
    (kpC_hasDerivAt_s hK hTc hM t s0 z' z)).add
    (kp11_J_hasDerivAt_s hK hTc hM t s0 z z')).neg
  exact h.differentiableAt

end RieszChaos.Proofs

end

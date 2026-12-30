module

public import RieszChaos.ProofsB.SoftReverse.SdxDRow

/-! # Norm bounds for the second-mark derivative of the propagator kernel (prefix `sdx_`, item (B), part 2)

Using `sdx_dkpC`, the derivative in the second mark is `-∫_{s..t} G`, where
`G r z z' = ‖∂_a Kx r z z'‖ + ∫ w, |kpC t r z w| * ‖∂_a Kx r w z'‖`.
Integrating `‖∂kpC‖` over the first (resp. second) mark and applying Fubini gives the bound
`(1+κ) Λ |t-s|`. -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Integrand of the derivative formula in the second mark. -/
noncomputable def sdgD_G (hK : WKernel μ Kx) (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (t r : ℝ)
    (z z' : Phase) : ℝ :=
  ‖m2_secL (Kx r) z z'‖ + ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ

lemma sdgD_vol_uIoc (s t : ℝ) : volume.real (uIoc s t) = |t - s| := by
  rw [Set.uIoc, Real.volume_real_Ioc_of_le inf_le_sup, max_sub_min_eq_abs, abs_sub_comm]

lemma sdgD_int_uIoc {s t : ℝ} {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ r ∈ uIoc s t, |f r| ≤ C) : IntegrableOn f (uIoc s t) := by
  refine Integrable.mono' (g := fun _ => |C|)
    (intervalIntegrable_iff.1 (intervalIntegrable_const (c := |C|) (a := s) (b := t)))
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Real.norm_eq_abs]
  exact (h r hr).trans (le_abs_self C)

lemma sdgD_kpC_m4 (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t : ℝ) :
    Measurable (fun q : ℝ × Phase × Phase => kpC hK T t q.1 q.2.1 q.2.2) :=
  (kpC_continuous hK hTc hM).measurable.comp (measurable_const.prodMk measurable_id)

lemma sdgD_kpC_bdd_uIoc (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (s t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ uIoc s t, ∀ z w : Phase, |kpC hK T t r z w| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R (R := |s| + |t|) hK hTc hM (by positivity)
  refine ⟨B, hB0, fun r hr z w => ?_⟩
  have hmr : r ∈ Icc (-(|s| + |t|)) (|s| + |t|) := by
    rw [Set.mem_uIoc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
      linarith [neg_abs_le s, le_abs_self s, neg_abs_le t, le_abs_self t, abs_nonneg s, abs_nonneg t]
  have hmt : t ∈ Icc (-(|s| + |t|)) (|s| + |t|) := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t, abs_nonneg s, abs_nonneg t]
  exact hB t hmt r hmr z w

lemma sdgD_G_nonneg (hK : WKernel μ Kx) (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (t r : ℝ)
    (z z' : Phase) : 0 ≤ sdgD_G hK T t r z z' :=
  add_nonneg (norm_nonneg _) (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (norm_nonneg _))

lemma sdgD_G_le (hK : WKernel μ Kx) (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) {DK B : ℝ}
    (hB0 : 0 ≤ B)
    (hDK : ∀ (r : ℝ) (x : Phase × Phase), ‖fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) x‖ ≤ DK)
    {t r : ℝ} (hB : ∀ z w : Phase, |kpC hK T t r z w| ≤ B) (z z' : Phase) :
    sdgD_G hK T t r z z' ≤ DK + B * DK := by
  have h1 : ‖m2_secL (Kx r) z z'‖ ≤ DK := sdx_m2_norm hK hDK r z z'
  have hpt : ∀ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ≤ B * DK := fun w =>
    mul_le_mul (hB z w) (sdx_m2_norm hK hDK r w z') (norm_nonneg _) hB0
  have h2 : ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ≤ B * DK := by
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun w => |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖) (C := B * DK)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact hpt w)
    have h' : ‖∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ‖ ≤ B * DK := by
      simpa using h
    exact (Real.le_norm_self _).trans h'
  unfold sdgD_G
  linarith

lemma sdgD_abs_integral_le {f : Phase → ℝ} {B : ℝ} (h : ∀ z, |f z| ≤ B) :
    |∫ z, f z ∂μ| ≤ B := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h z)
  have h2 : ‖∫ z, f z ∂μ‖ ≤ B := by simpa using h1
  rwa [Real.norm_eq_abs] at h2

lemma sdgD_meas_G_r (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t : ℝ) (z z' : Phase) :
    Measurable (fun r : ℝ => sdgD_G hK T t r z z') := by
  have hm1 : Measurable (fun r : ℝ => ‖m2_secL (Kx r) z z'‖) :=
    ((sdx_m2_meas hK).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).norm
  have hk : Measurable (fun p : ℝ × Phase => kpC hK T t p.1 z p.2) :=
    (sdgD_kpC_m4 hK hTc hM t).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hm' : Measurable (fun p : ℝ × Phase => ‖m2_secL (Kx p.1) p.2 z'‖) :=
    ((sdx_m2_meas hK).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).norm
  have hJ : Measurable (fun p : ℝ × Phase => |kpC hK T t p.1 z p.2| * ‖m2_secL (Kx p.1) p.2 z'‖) :=
    (continuous_abs.measurable.comp hk).mul hm'
  have hW := sdx_meas_intE (μ := μ)
    (f := fun (r : ℝ) (w : Phase) => |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖) hJ
  exact hm1.add hW

lemma sdgD_meas_G_rz (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t : ℝ) (z' : Phase) :
    Measurable (fun p : ℝ × Phase => sdgD_G hK T t p.1 p.2 z') := by
  have hm1 : Measurable (fun p : ℝ × Phase => ‖m2_secL (Kx p.1) p.2 z'‖) :=
    ((sdx_m2_meas hK).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).norm
  have hJ : Measurable (fun q : (ℝ × Phase) × Phase =>
      |kpC hK T t q.1.1 q.1.2 q.2| * ‖m2_secL (Kx q.1.1) q.2 z'‖) :=
    (continuous_abs.measurable.comp ((sdgD_kpC_m4 hK hTc hM t).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
      ((((sdx_m2_meas hK).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const)))).norm)
  have hW := sdx_meas_intE (μ := μ) (α := ℝ × Phase)
    (f := fun (p : ℝ × Phase) (w : Phase) => |kpC hK T t p.1 p.2 w| * ‖m2_secL (Kx p.1) w z'‖) hJ
  exact hm1.add hW

lemma sdgD_meas_G_rz' (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t : ℝ) (z : Phase) :
    Measurable (fun p : ℝ × Phase => sdgD_G hK T t p.1 z p.2) := by
  have hm1 : Measurable (fun p : ℝ × Phase => ‖m2_secL (Kx p.1) z p.2‖) :=
    ((sdx_m2_meas hK).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).norm
  have hJ : Measurable (fun q : (ℝ × Phase) × Phase =>
      |kpC hK T t q.1.1 z q.2| * ‖m2_secL (Kx q.1.1) q.2 q.1.2‖) :=
    (continuous_abs.measurable.comp ((sdgD_kpC_m4 hK hTc hM t).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)))).mul
      (((sdx_m2_meas hK).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).norm)
  have hW := sdx_meas_intE (μ := μ) (α := ℝ × Phase)
    (f := fun (p : ℝ × Phase) (w : Phase) => |kpC hK T t p.1 z w| * ‖m2_secL (Kx p.1) w p.2‖) hJ
  exact hm1.add hW

/-- Swap of an integral with a product of a kernel and a function of the inner variable. -/
lemma sdgD_swap_L3 {K : Phase → Phase → ℝ} (hKm : Measurable (fun p : Phase × Phase => K p.1 p.2))
    {D : ℝ} (hKD : ∀ x y, |K x y| ≤ D) {g : Phase → ℝ} (hgm : Measurable g) {E : ℝ}
    (hgE : ∀ w, |g w| ≤ E) :
    ∫ y, ∫ w, K y w * g w ∂μ ∂μ = ∫ w, (∫ y, K y w ∂μ) * g w ∂μ := by
  have hint : Integrable (Function.uncurry fun y w => K y w * g w) (μ.prod μ) :=
    sdx_bdd_int2 (D := D * E) (hKm.mul (hgm.comp measurable_snd)) (fun p => by
      show |K p.1 p.2 * g p.2| ≤ D * E
      rw [abs_mul]
      exact mul_le_mul (hKD p.1 p.2) (hgE p.2) (abs_nonneg _) ((abs_nonneg _).trans (hKD p.1 p.2)))
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact integral_mul_const (g w) (fun y => K y w)

/-- Swap of an integral with a product of a function of the outer-inner pair and a function of the outer variable. -/
lemma sdgD_swap_L2 {g : Phase → ℝ} (hgm : Measurable g) {E : ℝ} (hgE : ∀ w, |g w| ≤ E)
    {c : Phase → Phase → ℝ} (hcm : Measurable (fun p : Phase × Phase => c p.1 p.2)) {D : ℝ}
    (hcD : ∀ w y, |c w y| ≤ D) :
    ∫ y, ∫ w, g w * c w y ∂μ ∂μ = ∫ w, g w * ∫ y, c w y ∂μ ∂μ := by
  have hint : Integrable (Function.uncurry fun y w => g w * c w y) (μ.prod μ) :=
    sdx_bdd_int2 (D := E * D) ((hgm.comp measurable_snd).mul
      (hcm.comp (measurable_snd.prodMk measurable_fst))) (fun p => by
      show |g p.2 * c p.2 p.1| ≤ E * D
      rw [abs_mul]
      exact mul_le_mul (hgE p.2) (hcD p.2 p.1) (abs_nonneg _) ((abs_nonneg _).trans (hgE p.2)))
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact integral_const_mul (g w) (fun y => c w y)

/-- Fubini bound: integrating the r-integral over `uIoc s t` outside the mark integral. -/
lemma sdgD_swap_outer {s t : ℝ} {G : ℝ → Phase → ℝ}
    (hGm : Measurable (fun p : ℝ × Phase => G p.1 p.2)) {C D : ℝ}
    (hG0 : ∀ r z, 0 ≤ G r z) (hGC : ∀ r ∈ uIoc s t, ∀ z, |G r z| ≤ C)
    (hD : ∀ r ∈ uIoc s t, ∫ z, G r z ∂μ ≤ D) :
    Integrable (fun z => ∫ r in uIoc s t, G r z) μ ∧
      ∫ z, (∫ r in uIoc s t, G r z) ∂μ ≤ D * |t - s| := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc s t)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    rw [Set.uIoc]
    exact measure_Ioc_lt_top
  have hmeas : MeasurableSet {q : Phase × ℝ | ‖G q.2 q.1‖ ≤ |C|} :=
    measurableSet_le ((hGm.comp measurable_swap).norm) measurable_const
  have hint : Integrable (Function.uncurry fun (z : Phase) (r : ℝ) => G r z)
      (μ.prod (volume.restrict (uIoc s t))) := by
    refine Integrable.mono' (integrable_const |C|) (hGm.comp measurable_swap).aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (p := fun q : Phase × ℝ => ‖G q.2 q.1‖ ≤ |C|) hmeas).2
      (ae_of_all _ fun z => ?_)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [Real.norm_eq_abs]
    exact (hGC r hr z).trans (le_abs_self C)
  have hswap : ∫ z, (∫ r in uIoc s t, G r z) ∂μ = ∫ r in uIoc s t, ∫ z, G r z ∂μ :=
    integral_integral_swap hint
  have hmeasZ : Measurable (fun z : Phase => ∫ r, G r z ∂(volume.restrict (uIoc s t))) :=
    ((hGm.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (uIoc s t))).measurable
  have hvol : (volume.restrict (uIoc s t)).real univ = |t - s| := by
    rw [measureReal_restrict_apply_univ, sdgD_vol_uIoc]
  have hzb : ∀ z, ‖∫ r, G r z ∂(volume.restrict (uIoc s t))‖ ≤ C * |t - s| := fun z => by
    have hb : ∀ᵐ r ∂(volume.restrict (uIoc s t)), ‖G r z‖ ≤ C :=
      (ae_restrict_mem measurableSet_uIoc).mono fun r hr => by
        rw [Real.norm_eq_abs]; exact hGC r hr z
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (uIoc s t)) (C := C) hb
    rw [hvol] at h
    exact h
  have hI2 : Integrable (fun z => ∫ r in uIoc s t, G r z) μ :=
    Integrable.mono' (integrable_const (C * |t - s|)) hmeasZ.aestronglyMeasurable
      (ae_of_all _ fun z => hzb z)
  refine ⟨hI2, ?_⟩
  rw [hswap]
  have hnn : ∀ᵐ r ∂(volume.restrict (uIoc s t)), 0 ≤ ∫ z, G r z ∂μ :=
    ae_of_all _ fun r => integral_nonneg fun z => hG0 r z
  have hDi : IntegrableOn (fun _ : ℝ => D) (uIoc s t) :=
    intervalIntegrable_iff.1 (intervalIntegrable_const (c := D) (a := s) (b := t))
  have hmono := integral_mono_of_nonneg hnn hDi
    ((ae_restrict_mem measurableSet_uIoc).mono fun r hr => hD r hr)
  refine hmono.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, sdgD_vol_uIoc]
  ring

/-- Pointwise bound: `‖∂kpC(s) z z'‖ ≤ ∫_{uIoc s t} G r z z'`. -/
lemma sdgD_pt_bound [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (T r)) (t s : ℝ) (z z' : Phase) {DK B : ℝ}
    (hB0 : 0 ≤ B)
    (hDK : ∀ (r : ℝ) (x : Phase × Phase), ‖fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) x‖ ≤ DK)
    (hB : ∀ r ∈ uIoc s t, ∀ z w : Phase, |kpC hK T t r z w| ≤ B) :
    ‖fderiv ℝ (fun a => kpC hK T t s z a) z'‖ ≤ ∫ r in uIoc s t, sdgD_G hK T t r z z' := by
  rw [sdx_dkpC hK hTc hM hR t s z z']
  simp_rw [sdx_slot_fderiv hK]
  rw [norm_neg]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hint : IntegrableOn (fun r => sdgD_G hK T t r z z') (uIoc s t) :=
    sdgD_int_uIoc (sdgD_meas_G_r hK hTc hM t z z') (C := DK + B * DK) (fun r hr => by
      rw [abs_of_nonneg (sdgD_G_nonneg hK T t r z z')]
      exact sdgD_G_le hK T hB0 hDK (hB r hr) z z')
  refine integral_mono_of_nonneg (ae_of_all _ fun r => norm_nonneg _) hint
    ((ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_)
  have h1 := norm_add_le (m2_secL (Kx r) z z') (∫ w, kpC hK T t r z w • m2_secL (Kx r) w z' ∂μ)
  have h2 : ‖∫ w, kpC hK T t r z w • m2_secL (Kx r) w z' ∂μ‖
      ≤ ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (ae_of_all _ fun w => by simp [norm_smul])))
  unfold sdgD_G
  linarith

/-- Inner bound, integrating over the first mark with the second mark fixed. -/
lemma sdgD_inner_z (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t r : ℝ) {κ Λ B DK : ℝ} (hκ0 : 0 ≤ κ) (hB0 : 0 ≤ B)
    (hB : ∀ z w : Phase, |kpC hK T t r z w| ≤ B)
    (hDK : ∀ (r : ℝ) (x : Phase × Phase), ‖fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) x‖ ≤ DK)
    (hκ2 : ∀ w : Phase, ∫ z, |kpC hK T t r z w| ∂μ ≤ κ)
    (hΛ1 : ∀ z' : Phase, ∫ z, ‖m2_secL (Kx r) z z'‖ ∂μ ≤ Λ) (z' : Phase) :
    ∫ z, sdgD_G hK T t r z z' ∂μ ≤ (1 + κ) * Λ := by
  have hm1 : Measurable (fun z : Phase => ‖m2_secL (Kx r) z z'‖) :=
    ((sdx_m2_meas hK).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).norm
  have ha : Integrable (fun z : Phase => ‖m2_secL (Kx r) z z'‖) μ :=
    sdx_bdd_int (μ := μ) hm1 (D := DK) (fun z => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact sdx_m2_norm hK hDK r z z')
  have hJ : Measurable (fun p : Phase × Phase => |kpC hK T t r p.1 p.2| * ‖m2_secL (Kx r) p.2 z'‖) :=
    (continuous_abs.measurable.comp ((sdgD_kpC_m4 hK hTc hM t).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).mul
      ((((sdx_m2_meas hK).comp (measurable_const.prodMk (measurable_snd.prodMk measurable_const)))).norm)
  have hbm : Measurable (fun z : Phase => ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ) :=
    sdx_meas_intE (μ := μ)
      (f := fun (z w : Phase) => |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖) hJ
  have hbb : ∀ z : Phase, |∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ| ≤ B * DK :=
    fun z => sdgD_abs_integral_le (μ := μ) (f := fun w => |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖)
      (B := B * DK) (fun w => by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (hB z w) (sdx_m2_norm hK hDK r w z') (norm_nonneg _) hB0)
  have hb : Integrable (fun z : Phase => ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ) μ :=
    sdx_bdd_int (μ := μ) hbm (D := B * DK) hbb
  have hsplit : ∫ z, sdgD_G hK T t r z z' ∂μ
      = (∫ z, ‖m2_secL (Kx r) z z'‖ ∂μ)
        + ∫ z, ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ∂μ := by
    unfold sdgD_G
    exact integral_add ha hb
  have hA : ∫ z, ‖m2_secL (Kx r) z z'‖ ∂μ ≤ Λ := hΛ1 z'
  have hKm : Measurable (fun p : Phase × Phase => |kpC hK T t r p.1 p.2|) :=
    continuous_abs.measurable.comp ((sdgD_kpC_m4 hK hTc hM t).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  have hKD : ∀ x y : Phase, |(fun x y => |kpC hK T t r x y|) x y| ≤ B := fun x y => by
    show |(|kpC hK T t r x y|)| ≤ B
    rw [abs_abs]; exact hB x y
  have hgm : Measurable (fun w : Phase => ‖m2_secL (Kx r) w z'‖) :=
    ((sdx_m2_meas hK).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).norm
  have hgE : ∀ w : Phase, |‖m2_secL (Kx r) w z'‖| ≤ DK := fun w => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact sdx_m2_norm hK hDK r w z'
  have hsw := sdgD_swap_L3 (μ := μ) (K := fun z w => |kpC hK T t r z w|) hKm hKD hgm hgE
  have hJw : Measurable (fun p : Phase × Phase => |kpC hK T t r p.2 p.1|) :=
    continuous_abs.measurable.comp ((sdgD_kpC_m4 hK hTc hM t).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  have hmI : Measurable (fun w : Phase => ∫ z, |kpC hK T t r z w| ∂μ) :=
    sdx_meas_intE (μ := μ) (f := fun (w z : Phase) => |kpC hK T t r z w|) hJw
  have hI1bd : ∀ w : Phase, |(∫ z, |kpC hK T t r z w| ∂μ) * ‖m2_secL (Kx r) w z'‖| ≤ B * DK :=
    fun w => by
      have hIw := sdgD_abs_integral_le (μ := μ) (f := fun z => |kpC hK T t r z w|) (B := B)
        (fun z => by rw [abs_abs]; exact hB z w)
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul hIw (sdx_m2_norm hK hDK r w z') (norm_nonneg _) hB0
  have hI1 : Integrable (fun w : Phase => (∫ z, |kpC hK T t r z w| ∂μ) * ‖m2_secL (Kx r) w z'‖) μ :=
    sdx_bdd_int (μ := μ) (hmI.mul hgm) hI1bd
  have hI2 : Integrable (fun w : Phase => κ * ‖m2_secL (Kx r) w z'‖) μ := ha.const_mul κ
  have hBp : ∫ z, ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ∂μ ≤ κ * Λ := by
    rw [show (∫ z, ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ∂μ)
        = ∫ w, (∫ z, |kpC hK T t r z w| ∂μ) * ‖m2_secL (Kx r) w z'‖ ∂μ from hsw]
    calc ∫ w, (∫ z, |kpC hK T t r z w| ∂μ) * ‖m2_secL (Kx r) w z'‖ ∂μ
        ≤ ∫ w, κ * ‖m2_secL (Kx r) w z'‖ ∂μ :=
          integral_mono hI1 hI2 (fun w => mul_le_mul_of_nonneg_right (hκ2 w) (norm_nonneg _))
      _ = κ * ∫ w, ‖m2_secL (Kx r) w z'‖ ∂μ := integral_const_mul κ _
      _ ≤ κ * Λ := mul_le_mul_of_nonneg_left (hΛ1 z') hκ0
  calc ∫ z, sdgD_G hK T t r z z' ∂μ
      = (∫ z, ‖m2_secL (Kx r) z z'‖ ∂μ)
        + ∫ z, ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ∂μ := hsplit
    _ ≤ Λ + κ * Λ := add_le_add hA hBp
    _ = (1 + κ) * Λ := by ring

/-- Inner bound, integrating over the second mark with the first mark fixed. -/
lemma sdgD_inner_w (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t r : ℝ) {κ Λ B DK : ℝ} (hκ0 : 0 ≤ κ) (hB0 : 0 ≤ B)
    (hDK : ∀ (r : ℝ) (x : Phase × Phase), ‖fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) x‖ ≤ DK)
    (z : Phase) (hB : ∀ w : Phase, |kpC hK T t r z w| ≤ B)
    (hκ1 : ∫ w, |kpC hK T t r z w| ∂μ ≤ κ)
    (hΛ2 : ∀ w : Phase, ∫ y, ‖m2_secL (Kx r) w y‖ ∂μ ≤ Λ) :
    ∫ z', sdgD_G hK T t r z z' ∂μ ≤ (1 + κ) * Λ := by
  have hΛ0 : 0 ≤ Λ := (integral_nonneg fun y => norm_nonneg _).trans (hΛ2 z)
  have hm1 : Measurable (fun z' : Phase => ‖m2_secL (Kx r) z z'‖) :=
    ((sdx_m2_meas hK).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).norm
  have ha : Integrable (fun z' : Phase => ‖m2_secL (Kx r) z z'‖) μ :=
    sdx_bdd_int (μ := μ) hm1 (D := DK) (fun z' => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact sdx_m2_norm hK hDK r z z')
  have hgm : Measurable (fun w : Phase => |kpC hK T t r z w|) :=
    continuous_abs.measurable.comp ((sdgD_kpC_m4 hK hTc hM t).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hgE : ∀ w : Phase, |(fun w => |kpC hK T t r z w|) w| ≤ B := fun w => by
    show |(|kpC hK T t r z w|)| ≤ B
    rw [abs_abs]; exact hB w
  have hcm : Measurable (fun p : Phase × Phase => ‖m2_secL (Kx r) p.1 p.2‖) :=
    ((sdx_m2_meas hK).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).norm
  have hcD : ∀ w y : Phase, |‖m2_secL (Kx r) w y‖| ≤ DK := fun w y => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact sdx_m2_norm hK hDK r w y
  have hsw := sdgD_swap_L2 (μ := μ) (g := fun w => |kpC hK T t r z w|) hgm hgE hcm hcD
  have hJ : Measurable (fun p : Phase × Phase => |kpC hK T t r z p.2| * ‖m2_secL (Kx r) p.2 p.1‖) :=
    (continuous_abs.measurable.comp ((sdgD_kpC_m4 hK hTc hM t).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))).mul
      ((sdx_m2_meas hK).comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).norm
  have hbm : Measurable (fun y : Phase => ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w y‖ ∂μ) :=
    sdx_meas_intE (μ := μ)
      (f := fun (y w : Phase) => |kpC hK T t r z w| * ‖m2_secL (Kx r) w y‖) hJ
  have hbb : ∀ y : Phase, |∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w y‖ ∂μ| ≤ B * DK :=
    fun y => sdgD_abs_integral_le (μ := μ) (f := fun w => |kpC hK T t r z w| * ‖m2_secL (Kx r) w y‖)
      (B := B * DK) (fun w => by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (hB w) (sdx_m2_norm hK hDK r w y) (norm_nonneg _) hB0)
  have hb : Integrable (fun y : Phase => ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w y‖ ∂μ) μ :=
    sdx_bdd_int (μ := μ) hbm (D := B * DK) hbb
  have hsplit : ∫ z', sdgD_G hK T t r z z' ∂μ
      = (∫ z', ‖m2_secL (Kx r) z z'‖ ∂μ)
        + ∫ z', ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ∂μ := by
    unfold sdgD_G
    exact integral_add ha hb
  have hmI : Measurable (fun w : Phase => ∫ y, ‖m2_secL (Kx r) w y‖ ∂μ) :=
    sdx_meas_intE (μ := μ) (f := fun (w y : Phase) => ‖m2_secL (Kx r) w y‖) hcm
  have hI3 : Integrable (fun w : Phase => |kpC hK T t r z w| * ∫ y, ‖m2_secL (Kx r) w y‖ ∂μ) μ :=
    sdx_bdd_int (μ := μ) (hgm.mul hmI) (D := B * DK) (fun w => by
      have hIw := sdgD_abs_integral_le (μ := μ) (f := fun y => ‖m2_secL (Kx r) w y‖) (B := DK)
        (fun y => by rw [abs_of_nonneg (norm_nonneg _)]; exact sdx_m2_norm hK hDK r w y)
      rw [abs_mul, abs_abs]
      exact mul_le_mul (hB w) hIw (abs_nonneg _) hB0)
  have hI4 : Integrable (fun w : Phase => |kpC hK T t r z w| * Λ) μ :=
    (sdx_bdd_int (μ := μ) hgm (D := B) (fun w => by
      show |(|kpC hK T t r z w|)| ≤ B
      rw [abs_abs]; exact hB w)).mul_const Λ
  have hBp : ∫ z', (∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ) ∂μ ≤ κ * Λ := by
    rw [show (∫ z', ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ∂μ)
        = ∫ w, |kpC hK T t r z w| * ∫ y, ‖m2_secL (Kx r) w y‖ ∂μ ∂μ from hsw]
    calc ∫ w, |kpC hK T t r z w| * ∫ y, ‖m2_secL (Kx r) w y‖ ∂μ ∂μ
        ≤ ∫ w, |kpC hK T t r z w| * Λ ∂μ :=
          integral_mono hI3 hI4 (fun w => mul_le_mul_of_nonneg_left (hΛ2 w) (abs_nonneg _))
      _ = (∫ w, |kpC hK T t r z w| ∂μ) * Λ := integral_mul_const _ _
      _ ≤ κ * Λ := mul_le_mul_of_nonneg_right hκ1 hΛ0
  calc ∫ z', sdgD_G hK T t r z z' ∂μ
      = (∫ z', ‖m2_secL (Kx r) z z'‖ ∂μ)
        + ∫ z', ∫ w, |kpC hK T t r z w| * ‖m2_secL (Kx r) w z'‖ ∂μ ∂μ := hsplit
    _ ≤ Λ + κ * Λ := add_le_add (hΛ2 z) hBp
    _ = (1 + κ) * Λ := by ring

/-- **Derivative bounds.** For `s,t` with the uniform bounds `κ`, `Λ` on the uIoc of `s,t`:
`∫ z ‖∂_a kpC(s) z z'‖ ≤ (1+κ)Λ|t-s|` for each `z'`, and `∫ z' ‖∂_a kpC(s) z z'‖ ≤ (1+κ)Λ|t-s|` for each `z`. -/
theorem sdgD_drow [μ.IsOpenPosMeasure] (hK : WKernel μ Kx) {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (T r)) (t s κ Λ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ1 : ∀ r ∈ uIoc s t, ∀ z : Phase, ∫ w, |kpC hK T t r z w| ∂μ ≤ κ)
    (hκ2 : ∀ r ∈ uIoc s t, ∀ w : Phase, ∫ z, |kpC hK T t r z w| ∂μ ≤ κ)
    (hΛ1 : ∀ r ∈ uIoc s t, ∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun a => Kx r z a) z'‖ ∂μ ≤ Λ)
    (hΛ2 : ∀ r ∈ uIoc s t, ∀ z : Phase, ∫ z', ‖fderiv ℝ (fun a => Kx r z a) z'‖ ∂μ ≤ Λ) :
    (∀ z' : Phase, ∫ z, ‖fderiv ℝ (fun a => kpC hK T t s z a) z'‖ ∂μ ≤ (1 + κ) * Λ * |t - s|) ∧
    (∀ z : Phase, ∫ z', ‖fderiv ℝ (fun a => kpC hK T t s z a) z'‖ ∂μ ≤ (1 + κ) * Λ * |t - s|) := by
  obtain ⟨DK, -, hDK⟩ := hK.dbd
  obtain ⟨B, hB0, hB⟩ := sdgD_kpC_bdd_uIoc hK hTc hM s t
  have hΛ1' : ∀ r ∈ uIoc s t, ∀ z' : Phase, ∫ z, ‖m2_secL (Kx r) z z'‖ ∂μ ≤ Λ := fun r hr z' => by
    have h := hΛ1 r hr z'
    simp only [sdx_slot_fderiv hK] at h
    exact h
  have hΛ2' : ∀ r ∈ uIoc s t, ∀ z : Phase, ∫ z', ‖m2_secL (Kx r) z z'‖ ∂μ ≤ Λ := fun r hr z => by
    have h := hΛ2 r hr z
    simp only [sdx_slot_fderiv hK] at h
    exact h
  constructor
  · intro z'
    obtain ⟨hI, hle⟩ := sdgD_swap_outer (μ := μ) (G := fun r z => sdgD_G hK T t r z z')
      (sdgD_meas_G_rz hK hTc hM t z') (fun r z => sdgD_G_nonneg hK T t r z z') (C := DK + B * DK)
      (fun r hr z => by
        rw [abs_of_nonneg (sdgD_G_nonneg hK T t r z z')]
        exact sdgD_G_le hK T hB0 hDK (hB r hr) z z')
      (D := (1 + κ) * Λ)
      (fun r hr => sdgD_inner_z hK hTc hM t r hκ0 hB0 (hB r hr) hDK (hκ2 r hr) (hΛ1' r hr) z')
    calc ∫ z, ‖fderiv ℝ (fun a => kpC hK T t s z a) z'‖ ∂μ
        ≤ ∫ z, (∫ r in uIoc s t, sdgD_G hK T t r z z') ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) hI
            (ae_of_all _ fun z => sdgD_pt_bound hK hTc hM hR t s z z' hB0 hDK hB)
      _ ≤ (1 + κ) * Λ * |t - s| := hle
  · intro z
    obtain ⟨hI, hle⟩ := sdgD_swap_outer (μ := μ) (G := fun r z' => sdgD_G hK T t r z z')
      (sdgD_meas_G_rz' hK hTc hM t z) (fun r z' => sdgD_G_nonneg hK T t r z z') (C := DK + B * DK)
      (fun r hr z' => by
        rw [abs_of_nonneg (sdgD_G_nonneg hK T t r z z')]
        exact sdgD_G_le hK T hB0 hDK (hB r hr) z z')
      (D := (1 + κ) * Λ)
      (fun r hr => sdgD_inner_w hK hTc hM t r hκ0 hB0 hDK z (fun w => hB r hr z w) (hκ1 r hr z)
        (hΛ2' r hr))
    calc ∫ z', ‖fderiv ℝ (fun a => kpC hK T t s z a) z'‖ ∂μ
        ≤ ∫ z', (∫ r in uIoc s t, sdgD_G hK T t r z z') ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _) hI
            (ae_of_all _ fun z' => sdgD_pt_bound hK hTc hM hR t s z z' hB0 hDK hB)
      _ ≤ (1 + κ) * Λ * |t - s| := hle

end RieszChaos.ProofsB

module

public import ChaosF.Final.Proofs.WeaB1

/-! # Job W3, step (b): integrability and the two integration-by-parts identities (prefix `wbt_`)

For `t` in the padded window and the Vlasov datum `f`, the test `φ` of `WeakTest`:
* `wbt_ibp_x`: `∫ φ ∂_x f·v = - ∫ ∂_x φ·v f` (fibres in `x`, direction `v`);
* `wbt_ibp_v`: `∫ φ ∂_v f·E = - ∫ ∂_v φ·E f` (fibres in `v`, direction `E(x)`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

theorem wbt_int_ve {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Phase => (1 + ‖z.2‖) * wbt_e c z) volume := by
  have h1 : Integrable (fun x : Pos => Real.exp (-(c * ‖x‖))) volume :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  refine (h1.mul_prod (wbt_int_v hc)).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [wbt_e]
  ring

theorem wbt_phase_int {c : ℝ} (hc : 0 < c) {g : Phase → ℝ} (hm : Measurable g) {M : ℝ}
    (hb : ∀ z, ‖g z‖ ≤ M * ((1 + ‖z.2‖) * wbt_e c z)) : Integrable g volume :=
  Integrable.mono' ((wbt_int_ve hc).const_mul M) hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

theorem wbt_fib_x {c : ℝ} (hc : 0 < c) {g : Pos → ℝ} (hm : Measurable g) (v : Pos) {M : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ M * wbt_e c (x, v)) : Integrable g volume := by
  have h1 : Integrable (fun x : Pos => M * (Real.exp (-(c * ‖x‖)) * Real.exp (-(c * ‖v‖)))) volume :=
    ((CoulombCutoff.integrable_exp_neg_const_mul_norm hc).mul_const _).const_mul M
  exact Integrable.mono' h1 hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    have := hb x
    simp only [wbt_e] at this
    exact this)

theorem wbt_fib_v {c : ℝ} (hc : 0 < c) {g : Pos → ℝ} (hm : Measurable g) (x : Pos) {M : ℝ}
    (hb : ∀ v, ‖g v‖ ≤ M * wbt_e c (x, v)) : Integrable g volume := by
  have h1 : Integrable (fun v : Pos => (M * Real.exp (-(c * ‖x‖))) * Real.exp (-(c * ‖v‖))) volume :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm hc).const_mul _
  exact Integrable.mono' h1 hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
    have := hb v
    simp only [wbt_e] at this
    linarith [this, show M * (Real.exp (-(c * ‖x‖)) * Real.exp (-(c * ‖v‖))) =
      (M * Real.exp (-(c * ‖x‖))) * Real.exp (-(c * ‖v‖)) by ring])

/-- The map `z ↦ G(s,z)` is continuous for `s` in the window. -/
theorem wbt_slice_cont {G : ℝ × Phase → ℝ} {T pad : ℝ} {n : WithTop ℕ∞}
    (hG : ContDiffOn ℝ n G (paddedWindow T pad ×ˢ (univ : Set Phase)))
    {s : ℝ} (hs : s ∈ paddedWindow T pad) : Continuous fun z : Phase => G (s, z) := by
  have hmap : Continuous fun z : Phase => ((s, z) : ℝ × Phase) := continuous_const.prodMk continuous_id
  exact hG.continuousOn.comp_continuous hmap (fun z => ⟨hs, mem_univ z⟩)

/-- Continuity of the derivative as a continuous linear map valued function of `z`. -/
theorem wbt_clm_cont {G : ℝ × Phase → ℝ} {T pad : ℝ} {n : WithTop ℕ∞}
    (hG : ContDiffOn ℝ n G (paddedWindow T pad ×ˢ (univ : Set Phase))) (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    Continuous fun z : Phase => fderiv ℝ G (s, z) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
    unfold paddedWindow
    exact isOpen_Ioo.prod isOpen_univ
  have hc := hG.continuousOn_fderiv_of_isOpen hopen hn
  have hmap : Continuous fun z : Phase => ((s, z) : ℝ × Phase) := continuous_const.prodMk continuous_id
  exact hc.comp_continuous hmap (fun z => ⟨hs, mem_univ z⟩)

/-- Measurability of `z ↦ ∂G(s,z)(0,(0,E(z.1)))` for a measurable `E`. -/
theorem wbt_Eapply_meas {G : ℝ × Phase → ℝ} {T pad : ℝ} {n : WithTop ℕ∞}
    (hG : ContDiffOn ℝ n G (paddedWindow T pad ×ˢ (univ : Set Phase))) (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) {E : Pos → Pos} (hE : Measurable E) :
    Measurable fun z : Phase => fderiv ℝ G (s, z) (0, (0, E z.1)) := by
  have hcl := wbt_clm_cont hG hn hs
  have hB : Continuous fun p : Phase × Pos => fderiv ℝ G (s, p.1) (0, (0, p.2)) :=
    (hcl.comp continuous_fst).clm_apply (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
  exact hB.measurable.comp (measurable_id.prodMk (hE.comp measurable_fst))

/-- The Coulomb kernel is measurable. -/
theorem wbt_K_meas : Measurable (fun z : Pos => CoulombCutoff.coulombKernel 1 z) := by
  unfold CoulombCutoff.coulombKernel
  exact (measurable_const.mul ((measurable_norm.pow_const 3).inv)).smul measurable_id

/-- The self-field `E_t = K * rho_t` is measurable in `x` when `f_t` is measurable. -/
theorem wbt_E_meas {f : ℝ → Phase → ℝ} (t : ℝ) (hfm : Measurable (f t)) :
    Measurable (fun x : Pos => E f t x) := by
  have hρ : Measurable (fun y : Pos => CoulombCutoff.spatialDensity f t y) :=
    (hfm.stronglyMeasurable.integral_prod_right').measurable
  have hG : Measurable (fun p : Pos × Pos =>
      CoulombCutoff.spatialDensity f t p.2 • CoulombCutoff.coulombKernel 1 (p.1 - p.2)) :=
    (hρ.comp measurable_snd).smul (wbt_K_meas.comp (measurable_fst.sub measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

/-- The sup bound of the self-field. -/
theorem wbt_E_bd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) : ‖E f t x‖ ≤ C := by
  have h := hf.field_score_derivatives t ht (x, 0) 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h
  have h0 : 0 ≤ ‖score f t (x, 0)‖ := norm_nonneg _
  simp only at h
  linarith

/-- Directional derivative of `f_t` in the velocity-free direction `(0,w)`. -/
theorem wbt_dirF_bd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) (w : Phase) :
    ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, w)‖ ≤ C * wbt_e c z * ‖w‖ := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
    wbt_diff hf.smooth (by simp) ht z
  rw [wbt_snd hd w]
  calc ‖fderiv ℝ (fun z' : Phase => f t z') z w‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * wbt_e c z) * ‖w‖ := mul_le_mul_of_nonneg_right (wbt_df_bd hf ht z) (norm_nonneg _)
    _ = C * wbt_e c z * ‖w‖ := by ring

/-- Directional derivative of `φ_t` in the velocity direction `(0,w)`. -/
theorem wbt_dirΦ_bd {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) (w : Phase) :
    ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) (0, w)‖ ≤ K * ‖w‖ := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) :=
    wbt_diff hφ.time_C1 (by norm_num) ht z
  rw [wbt_snd hd w]
  have h1 := hφ.bounded t ht z 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h1
  calc ‖fderiv ℝ (fun z' : Phase => φ t z') z w‖ ≤ ‖fderiv ℝ (φ t) z‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end ChaosF

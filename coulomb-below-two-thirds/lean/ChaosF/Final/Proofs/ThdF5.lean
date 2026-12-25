module

public import ChaosF.Final.Proofs.ThdF4

/-! # Thermal potential, F5: the Fubini identities at a fixed time `s` and point `x0`.

With `z = x0 - y`, the time part `int ‖y‖⁻¹ partial_t f (x0-y,v)` equals `dtPot`, and the space part
`int ‖y‖⁻¹ grad_z f(x0-y,v) dy` equals `-E(x0)`, by the key identity K1 (`thd_K1`) applied to the slices
`z ↦ f_s(z,v)` and the vanishing `thd_vel_zero`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

lemma thd_K_norm (z : Pos) : ‖CoulombCutoff.coulombKernel 1 z‖ = (‖z‖ ^ 2)⁻¹ := by
  unfold CoulombCutoff.coulombKernel
  rw [one_mul, norm_smul, norm_inv, norm_pow, norm_norm]
  by_cases h0 : ‖z‖ = 0
  · simp [h0]
  · field_simp

lemma thd_K_meas : Measurable (fun z : Pos => CoulombCutoff.coulombKernel 1 z) := by
  unfold CoulombCutoff.coulombKernel
  exact (measurable_const.mul ((measurable_norm.pow_const 3).inv)).smul measurable_id

lemma thd_Kx_meas (x0 : Pos) : Measurable (fun p : Phase => CoulombCutoff.coulombKernel 1 (x0 - p.1)) :=
  thd_K_meas.comp (measurable_const.sub measurable_fst)

lemma thd_sing2_shift {c : ℝ} (hc : 0 < c) (x0 : Pos) :
    Integrable (fun y : Pos => (‖y - x0‖ ^ 2)⁻¹ * Real.exp (-(c * ‖y‖))) := by
  have h := thb_sing_integrable (c := c) hc (α := 2) (by norm_num) (by norm_num) x0
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [thb_w]
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]

lemma thd_exp_le_one (hf : ThermalData γ T pad C c f) (v : Pos) : Real.exp (-(c * ‖v‖)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg v, hf.c_pos])

/-- The slice `z ↦ f_s(z,v)` has the bound `|f_s(z,v)| ≤ C exp(-c|z|)`. -/
lemma thd_f_slice_bound (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (z v : Pos) :
    |f s (z, v)| ≤ C * Real.exp (-(c * ‖z‖)) := by
  have h := thd_f_bound_prod hf hs (z, v)
  dsimp only at h
  rw [← Real.norm_eq_abs]
  refine h.trans ?_
  have h1 := thd_exp_le_one hf v
  have h2 : 0 ≤ Real.exp (-(c * ‖z‖)) := (Real.exp_pos _).le
  calc C * (Real.exp (-(c * ‖z‖)) * Real.exp (-(c * ‖v‖)))
      ≤ C * (Real.exp (-(c * ‖z‖)) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) hf.C_pos.le
    _ = C * Real.exp (-(c * ‖z‖)) := by ring

/-- The `z`-derivative of the slice is bounded by `C exp(-c|z|)`. -/
lemma thd_slice_bound (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (v z : Pos) :
    ‖fderiv ℝ (fun z' : Pos => f s (z', v)) z‖ ≤ C * Real.exp (-(c * ‖z‖)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hf.C_pos.le (Real.exp_pos _).le) (fun e => ?_)
  rw [thd_slice_z_fderiv hf hs z v e]
  have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (f s) (z, v)) ((e, 0) : Phase))
  have h2 := thd_fd_bound_prod hf hs (z, v)
  dsimp only at h2
  have h3 : ‖((e, 0) : Phase)‖ ≤ ‖e‖ := by simp [Prod.norm_def]
  have h4 := thd_exp_le_one hf v
  have h5 : ‖fderiv ℝ (f s) (z, v)‖ * ‖((e, 0) : Phase)‖ ≤
      (C * (Real.exp (-(c * ‖z‖)) * Real.exp (-(c * ‖v‖)))) * ‖e‖ :=
    mul_le_mul h2 h3 (norm_nonneg _)
      (mul_nonneg hf.C_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have h6 : (C * (Real.exp (-(c * ‖z‖)) * Real.exp (-(c * ‖v‖)))) * ‖e‖ ≤
      (C * Real.exp (-(c * ‖z‖))) * ‖e‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg e)
    calc C * (Real.exp (-(c * ‖z‖)) * Real.exp (-(c * ‖v‖)))
        ≤ C * (Real.exp (-(c * ‖z‖)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) hf.C_pos.le
      _ = C * Real.exp (-(c * ‖z‖)) := by ring
  exact (h1.trans h5).trans h6

/-- Integrability of `⟪K(x0-y), e⟫ f_s(y,v)` on the phase space. -/
lemma thd_K_int_e (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 e : Pos) :
    Integrable (fun p : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - p.1)) e * f s p) := by
  have hprod : Integrable (fun z : Pos × Pos => ((‖z.1 - x0‖ ^ 2)⁻¹ * Real.exp (-(c * ‖z.1‖))) *
      Real.exp (-(c * ‖z.2‖))) (volume.prod volume) :=
    Integrable.mul_prod (thd_sing2_shift hf.c_pos x0) (thb_w_integrable hf.c_pos)
  refine Integrable.mono' (hprod.const_mul (C * ‖e‖)) ?_ (Eventually.of_forall fun p => ?_)
  · exact (((thd_Kx_meas x0).inner measurable_const).mul ((thd_f_cont hf hs).measurable)).aestronglyMeasurable
  · rw [norm_mul]
    have h1 : ‖inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - p.1)) e‖ ≤ (‖p.1 - x0‖ ^ 2)⁻¹ * ‖e‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [thd_K_norm, norm_sub_rev]
    have h2 := thd_f_bound_prod hf hs p
    have h3 : ‖f s p‖ ≤ C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖))) := h2
    calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - p.1)) e‖ * ‖f s p‖
        ≤ ((‖p.1 - x0‖ ^ 2)⁻¹ * ‖e‖) * (C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖)))) :=
          mul_le_mul h1 h3 (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (norm_nonneg e))
      _ = (C * ‖e‖) * ((‖p.1 - x0‖ ^ 2)⁻¹ * Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖))) := by ring

/-- Integrability of `⟪K(x0-y), v⟫ f_s(y,v)` on the phase space (the time part of `dtPot`). -/
lemma thd_Kv_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) :
    Integrable (fun p : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - p.1)) p.2 * f s p) := by
  have hprod : Integrable (fun z : Pos × Pos => ((‖z.1 - x0‖ ^ 2)⁻¹ * Real.exp (-(c * ‖z.1‖))) *
      ((‖z.2‖ + 0) * Real.exp (-(c * ‖z.2‖)))) (volume.prod volume) :=
    Integrable.mul_prod (thd_sing2_shift hf.c_pos x0) (thd_moment_int hf.c_pos le_rfl)
  refine Integrable.mono' (hprod.const_mul C) ?_ (Eventually.of_forall fun p => ?_)
  · exact (((thd_Kx_meas x0).inner measurable_snd).mul ((thd_f_cont hf hs).measurable)).aestronglyMeasurable
  · rw [norm_mul]
    have h1 : ‖inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - p.1)) p.2‖ ≤ (‖p.1 - x0‖ ^ 2)⁻¹ * ‖p.2‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [thd_K_norm, norm_sub_rev]
    have h3 : ‖f s p‖ ≤ C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖))) := thd_f_bound_prod hf hs p
    calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - p.1)) p.2‖ * ‖f s p‖
        ≤ ((‖p.1 - x0‖ ^ 2)⁻¹ * ‖p.2‖) * (C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖)))) :=
          mul_le_mul h1 h3 (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (norm_nonneg _))
      _ = C * ((‖p.1 - x0‖ ^ 2)⁻¹ * Real.exp (-(c * ‖p.1‖)) * ((‖p.2‖ + 0) * Real.exp (-(c * ‖p.2‖)))) := by
          ring

lemma thd_eval_meas (t : ℝ) (x0 : Pos) (w : Phase → Phase) (hw : Measurable w) :
    Measurable (fun p : Phase => fderiv ℝ (f t) (x0 - p.1, p.2) (w p)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp ((thd_fd_meas t x0).prodMk hw)

/-- The time derivative integrand `‖y‖⁻¹ partial_t f_s(x0-y,v)`, with `partial_t f = fderiv F (s,z) (1,0)`. -/
noncomputable def thdDt (f : ℝ → Phase → ℝ) (s : ℝ) (x0 : Pos) (p : Phase) : ℝ :=
  ‖p.1‖⁻¹ * fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (s, (x0 - p.1, p.2)) (1, 0)

/-- The velocity-direction part `‖y‖⁻¹ grad_z f_s(x0-y,v) . v`. -/
noncomputable def thdA1 (f : ℝ → Phase → ℝ) (s : ℝ) (x0 : Pos) (p : Phase) : ℝ :=
  ‖p.1‖⁻¹ * fderiv ℝ (f s) (x0 - p.1, p.2) (p.2, 0)

/-- The field part `‖y‖⁻¹ grad_v f_s(x0-y,v) . E(x0-y)`, which integrates to zero in `v`. -/
noncomputable def thdA2 (f : ℝ → Phase → ℝ) (s : ℝ) (x0 : Pos) (p : Phase) : ℝ :=
  ‖p.1‖⁻¹ * fderiv ℝ (f s) (x0 - p.1, p.2) (0, E f s (x0 - p.1))

/-- The spatial-derivative integrand `‖y‖⁻¹ grad_z f_s(x0-y,v) . b`. -/
noncomputable def thdB (f : ℝ → Phase → ℝ) (s : ℝ) (x0 : Pos) (b : Pos) (p : Phase) : ℝ :=
  ‖p.1‖⁻¹ * fderiv ℝ (f s) (x0 - p.1, p.2) (b, 0)

lemma thdDt_meas (t : ℝ) (x0 : Pos) : Measurable (thdDt f t x0) := by
  unfold thdDt
  have hm : Measurable (fun p : Phase => fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (t, (x0 - p.1, p.2))) :=
    (measurable_fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2)).comp
      (measurable_const.prodMk ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  exact (measurable_fst.norm.inv).mul ((continuous_fst.clm_apply continuous_snd).measurable.comp (hm.prodMk measurable_const))

lemma thdDt_bound (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) (p : Phase) :
    ‖thdDt f s x0 p‖ ≤ ‖p.1‖⁻¹ * (‖fderiv ℝ (f s) (x0 - p.1, p.2)‖ * (‖p.2‖ + C)) := by
  unfold thdDt
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (thd_dt_bound hf hs _) (inv_nonneg.2 (norm_nonneg _))

lemma thdDt_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) :
    Integrable (thdDt f s x0) :=
  thd_fd_int_gen hf hs hf.c_pos hf.C_pos.le (thdDt f s x0) (thdDt_meas s x0) (thdDt_bound hf hs x0)

lemma thd_prod_int {g : Phase → ℝ} (h : Integrable g) :
    ∫ p, g p = ∫ y, ∫ v, g (y, v) := integral_prod g h

lemma thd_prod_symm_int {g : Phase → ℝ} (h : Integrable g) :
    ∫ p, g p = ∫ v, ∫ y, g (y, v) := integral_prod_symm g h

lemma thd_norm_pair_snd (w : Pos) (a : Pos) : ‖((a, w) : Phase)‖ ≤ ‖a‖ + ‖w‖ := thd_norm_pair_le a w

lemma thdA1_meas (s : ℝ) (x0 : Pos) : Measurable (thdA1 f s x0) := by
  unfold thdA1
  exact (measurable_fst.norm.inv).mul (thd_eval_meas s x0 (fun p => (p.2, 0)) (measurable_snd.prodMk measurable_const))

lemma thdA1_bound (s : ℝ) (x0 : Pos) (p : Phase) :
    ‖thdA1 f s x0 p‖ ≤ ‖p.1‖⁻¹ * (‖fderiv ℝ (f s) (x0 - p.1, p.2)‖ * (‖p.2‖ + 0)) := by
  unfold thdA1
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h := thd_norm_pair_le (0 : Pos) (0 : Pos)
  simp [Prod.norm_def]

lemma thdA1_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) :
    Integrable (thdA1 f s x0) :=
  thd_fd_int_gen hf hs hf.c_pos (le_refl (0 : ℝ)) (thdA1 f s x0) (thdA1_meas s x0) (thdA1_bound s x0)

lemma thdB_meas (t : ℝ) (x0 b : Pos) : Measurable (thdB f t x0 b) := by
  unfold thdB
  exact (measurable_fst.norm.inv).mul (thd_eval_meas t x0 (fun _ => (b, 0)) measurable_const)

lemma thdB_bound (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 b : Pos) (p : Phase) :
    ‖thdB f s x0 b p‖ ≤ ‖p.1‖⁻¹ * (‖fderiv ℝ (f s) (x0 - p.1, p.2)‖ * (‖p.2‖ + ‖b‖)) := by
  unfold thdB
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h := thd_norm_pair_le b (0 : Pos)
  simp only [norm_zero, add_zero] at h
  linarith [norm_nonneg p.2]

lemma thdB_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 b : Pos) :
    Integrable (thdB f s x0 b) :=
  thd_fd_int_gen hf hs hf.c_pos (norm_nonneg b) (thdB f s x0 b) (thdB_meas s x0 b) (thdB_bound hf hs x0 b)

lemma thdDt_split (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) (p : Phase) :
    thdDt f s x0 p = -(thdA1 f s x0 p) - thdA2 f s x0 p := by
  unfold thdDt thdA1 thdA2
  rw [thd_dt_eq hf hs (x0 - p.1, p.2)]
  dsimp only
  have hsplit : ((p.2, E f s (x0 - p.1)) : Phase) = (p.2, 0) + (0, E f s (x0 - p.1)) := by simp
  rw [hsplit, map_add]
  ring

lemma thdA2_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) :
    Integrable (thdA2 f s x0) := by
  have h : Integrable (fun p : Phase => -(thdDt f s x0 p) - thdA1 f s x0 p) :=
    ((thdDt_int hf hs x0).neg).sub (thdA1_int hf hs x0)
  refine h.congr (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [thdDt_split hf hs x0 p]
  ring

lemma thdA2_zero (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) :
    ∫ p : Phase, thdA2 f s x0 p = 0 := by
  rw [thd_prod_int (thdA2_int hf hs x0)]
  have h : ∀ y : Pos, ∫ v : Pos, thdA2 f s x0 (y, v) = 0 := by
    intro y
    unfold thdA2
    dsimp only
    rw [integral_const_mul, thd_vel_zero hf hs hf.c_pos (x0 - y) (E f s (x0 - y)), mul_zero]
  simp only [h, integral_zero]

lemma thd_slice_K1 (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 e v : Pos) :
    ∫ y : Pos, ‖y‖⁻¹ * fderiv ℝ (fun z : Pos => f s (z, v)) (x0 - y) e =
      -∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - y)) e * f s (y, v) :=
  thd_K1 hf.c_pos (thd_f_slice_cd hf hs v) (fun z => thd_f_slice_bound hf hs z v)
    (fun z => thd_slice_bound hf hs v z) x0 e

lemma thdA1_slice (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 v : Pos) :
    ∫ y : Pos, thdA1 f s x0 (y, v) =
      -∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - y)) v * f s (y, v) := by
  have h := thd_slice_K1 hf hs x0 v v
  simp only [thd_slice_z_fderiv hf hs] at h
  exact h

lemma thdB_slice (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 b v : Pos) :
    ∫ y : Pos, thdB f s x0 b (y, v) =
      -∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - y)) b * f s (y, v) := by
  have h := thd_slice_K1 hf hs x0 b v
  simp only [thd_slice_z_fderiv hf hs] at h
  exact h

lemma thdA1_integral (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) :
    ∫ p : Phase, thdA1 f s x0 p = -dtPot f s x0 := by
  rw [thd_prod_symm_int (thdA1_int hf hs x0)]
  simp only [thdA1_slice hf hs x0]
  rw [integral_neg]
  unfold dtPot
  congr 1
  exact (thd_prod_symm_int (thd_Kv_int hf hs x0)).symm

lemma thd_E_inner (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 b : Pos) :
    inner ℝ (E f s x0) b = ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - y)) b * rho f s y := by
  have hP : Integrable (fun p : Phase => f s p • CoulombCutoff.coulombKernel 1 (x0 - p.1)) := by
    have hprod : Integrable (fun z : Pos × Pos => ((‖z.1 - x0‖ ^ 2)⁻¹ * Real.exp (-(c * ‖z.1‖))) *
        Real.exp (-(c * ‖z.2‖))) (volume.prod volume) :=
      Integrable.mul_prod (thd_sing2_shift hf.c_pos x0) (thb_w_integrable hf.c_pos)
    refine Integrable.mono' (hprod.const_mul C) ?_ (Eventually.of_forall fun p => ?_)
    · exact (((thd_f_cont hf hs).measurable).smul (thd_Kx_meas x0)).aestronglyMeasurable
    · rw [norm_smul]
      have h1 : ‖CoulombCutoff.coulombKernel 1 (x0 - p.1)‖ ≤ (‖p.1 - x0‖ ^ 2)⁻¹ := by
        rw [thd_K_norm, norm_sub_rev]
      have h3 : ‖f s p‖ ≤ C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖))) := thd_f_bound_prod hf hs p
      calc ‖f s p‖ * ‖CoulombCutoff.coulombKernel 1 (x0 - p.1)‖
          ≤ (C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖)))) * (‖p.1 - x0‖ ^ 2)⁻¹ :=
            mul_le_mul h3 h1 (norm_nonneg _) (mul_nonneg hf.C_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        _ = C * (((‖p.1 - x0‖ ^ 2)⁻¹ * Real.exp (-(c * ‖p.1‖))) * Real.exp (-(c * ‖p.2‖))) := by ring
  have hg : Integrable (fun y : Pos => rho f s y • CoulombCutoff.coulombKernel 1 (x0 - y)) := by
    refine (hP.integral_prod_left).congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [integral_smul_const]
    rfl
  have hE : E f s x0 = ∫ y : Pos, rho f s y • CoulombCutoff.coulombKernel 1 (x0 - y) := rfl
  calc inner ℝ (E f s x0) b = inner ℝ b (E f s x0) := real_inner_comm b (E f s x0)
    _ = ∫ y : Pos, inner ℝ b (rho f s y • CoulombCutoff.coulombKernel 1 (x0 - y)) := by
        rw [hE, integral_inner hg b]
    _ = ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x0 - y)) b * rho f s y := by
        congr 1
        ext y
        rw [real_inner_smul_right, real_inner_comm (CoulombCutoff.coulombKernel 1 (x0 - y)) b, mul_comm]

lemma thdB_integral (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 b : Pos) :
    ∫ p : Phase, thdB f s x0 b p = -inner ℝ (E f s x0) b := by
  have hG := thd_K_int_e hf hs x0 b
  rw [thd_prod_symm_int (thdB_int hf hs x0 b)]
  simp only [thdB_slice hf hs x0 b]
  rw [integral_neg, thd_E_inner hf hs x0 b, neg_inj, ← thd_prod_symm_int hG, thd_prod_int hG]
  congr 1
  ext y
  dsimp only
  rw [integral_const_mul]
  rfl

lemma thdDt_integral (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x0 : Pos) :
    ∫ p : Phase, thdDt f s x0 p = dtPot f s x0 := by
  simp only [thdDt_split hf hs x0]
  have h1 : ∫ p : Phase, (-(thdA1 f s x0 p) - thdA2 f s x0 p) =
      (∫ p : Phase, -(thdA1 f s x0 p)) - ∫ p : Phase, thdA2 f s x0 p :=
    integral_sub (thdA1_int hf hs x0).neg (thdA2_int hf hs x0)
  rw [h1, integral_neg, thdA2_zero hf hs x0, thdA1_integral hf hs x0]
  ring

end ChaosF.Thd

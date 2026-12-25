module

public import ChaosF.Final.Proofs.ThdM2

/-! # Thermal Hessian bound, step M3: the spatial functional `D_s(x) e` and its Lipschitz bound.

`thdDD f s x e = int <K(q.1), e> . grad_x f_s(x - q.1, q.2) . q.2 dq` (the `q.2`-weighted position derivative of the
kernel integral, the term `int <K, e> q.2 . grad_x f` of `d/ds <E_s(x_s), e>`).
* `thd_DD_bound`: `|D_s(x) e| <= C MB |e|`, `MB = thdM c * thdB0 c`;
* `thd_DD_lip`: `|D_s(x) e - D_s(x') e| <= thdKD C c |e| |x - x'|` (second derivatives of `f_s`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- `D_s(x) e = int <K(q.1), e> . (q.2 . grad_x f_s(x - q.1, q.2)) dq`. -/
noncomputable def thdDD (f : ℝ → Phase → ℝ) (s : ℝ) (x e : Pos) : ℝ :=
  ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)

/-- The Lipschitz constant of `D` in the position. -/
noncomputable def thdKD (C c : ℝ) : ℝ := C * (Real.exp c + 2) * (thdM c * thdB0 c)

/-- The derivative of the slice `y ↦ fderiv (f s) (y, w)`. -/
lemma thd_fdx_hasFD (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (w y : Pos) :
    HasFDerivAt (fun y' : Pos => fderiv ℝ (f s) (y', w))
      ((fderiv ℝ (fderiv ℝ (f s)) (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) y := by
  have hcd : ContDiff ℝ 2 (f s) := (thd_slice_contDiff hf hs).of_le (by norm_cast)
  have hD : ContDiff ℝ 1 (fderiv ℝ (f s)) := hcd.fderiv_right (m := 1) (by norm_num)
  have hDd : HasFDerivAt (fderiv ℝ (f s)) (fderiv ℝ (fderiv ℝ (f s)) (y, w)) (y, w) :=
    (hD.differentiable (by norm_num) _).hasFDerivAt
  exact hDd.comp y (hasFDerivAt_prodMk_left y w)

/-- The map `y ↦ fderiv (f s) (y, w) (w, 0)` is differentiable. -/
lemma thd_g_hasFD (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (w y : Pos) :
    HasFDerivAt (fun y' : Pos => fderiv ℝ (f s) (y', w) (w, 0))
      (((fderiv ℝ (fderiv ℝ (f s)) (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)).flip (w, 0)) y := by
  have h := (thd_fdx_hasFD hf hs w y).clm_apply (hasFDerivAt_const ((w, 0) : Phase) y)
  convert h using 1
  simp

/-- Bound of the derivative of `y ↦ fderiv (f s) (y, w) (w, 0)`. -/
lemma thd_g_fderiv_le (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (w y : Pos) :
    ‖((fderiv ℝ (fderiv ℝ (f s)) (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)).flip (w, 0)‖
      ≤ C * (Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖w‖))) * ‖w‖ := by
  have hC := hf.C_pos.le
  have hc := hf.c_pos
  have hD2 : ‖fderiv ℝ (fderiv ℝ (f s)) (y, w)‖ ≤ C * (Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖w‖))) := by
    have e2 : ‖fderiv ℝ (fderiv ℝ (f s)) (y, w)‖ = ‖iteratedFDeriv ℝ 2 (f s) (y, w)‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [e2]
    have h := hf.density_derivatives s hs (y, w) 2 (by norm_num)
    refine h.trans (le_of_eq ?_)
    dsimp only
    rw [thd_k_exp_split]
  have hMn : ‖(fderiv ℝ (fderiv ℝ (f s)) (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
      ≤ ‖fderiv ℝ (fderiv ℝ (f s)) (y, w)‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
    calc ‖fderiv ℝ (fderiv ℝ (f s)) (y, w)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖
        ≤ ‖fderiv ℝ (fderiv ℝ (f s)) (y, w)‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg (fderiv ℝ (fderiv ℝ (f s)) (y, w)))
      _ = _ := mul_one _
  have hn : ‖((w, (0 : Pos)) : Phase)‖ = ‖w‖ := by simp
  set M := (fderiv ℝ (fderiv ℝ (f s)) (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos) with hM
  have hflip : ‖M.flip (w, 0)‖ ≤ ‖M‖ * ‖((w, 0) : Phase)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => ?_)
    rw [ContinuousLinearMap.flip_apply]
    calc ‖M u (w, 0)‖ ≤ ‖M u‖ * ‖((w, 0) : Phase)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖M‖ * ‖u‖) * ‖((w, 0) : Phase)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖M‖ * ‖((w, 0) : Phase)‖ * ‖u‖ := by ring
  refine hflip.trans ?_
  rw [hn]
  exact mul_le_mul (hMn.trans hD2) le_rfl (norm_nonneg _)
    (mul_nonneg hC (by positivity))

/-- Lipschitz bound of `a ↦ fderiv (f s) (a, w) (w, 0)` for `|a - b| <= 1`. -/
lemma thd_g_lip (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (w a b : Pos)
    (hab : ‖a - b‖ ≤ 1) :
    ‖fderiv ℝ (f s) (a, w) (w, 0) - fderiv ℝ (f s) (b, w) (w, 0)‖
      ≤ C * Real.exp c * (Real.exp (-(c * ‖a‖)) * Real.exp (-(c * ‖w‖))) * ‖w‖ * ‖a - b‖ := by
  have hc := hf.c_pos
  have hC := hf.C_pos
  set K := C * Real.exp c * (Real.exp (-(c * ‖a‖)) * Real.exp (-(c * ‖w‖))) * ‖w‖ with hK
  have hdiff : ∀ y : Pos, DifferentiableAt ℝ (fun y' : Pos => fderiv ℝ (f s) (y', w) (w, 0)) y :=
    fun y => (thd_g_hasFD hf hs w y).differentiableAt
  have hb : ∀ y ∈ Metric.closedBall a ‖a - b‖,
      ‖fderiv ℝ (fun y' : Pos => fderiv ℝ (f s) (y', w) (w, 0)) y‖ ≤ K := by
    intro y hy
    have hy' : ‖y - a‖ ≤ ‖a - b‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact hy
    have hn : ‖a‖ - ‖y‖ ≤ ‖a - y‖ := norm_sub_norm_le a y
    have hna : ‖a - y‖ = ‖y - a‖ := norm_sub_rev a y
    have hd1 : ‖a‖ - ‖y‖ ≤ 1 := by linarith
    have hm : c * (‖a‖ - ‖y‖) ≤ c * 1 := mul_le_mul_of_nonneg_left hd1 hc.le
    have hexp : Real.exp (-(c * ‖y‖)) ≤ Real.exp c * Real.exp (-(c * ‖a‖)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    rw [(thd_g_hasFD hf hs w y).fderiv]
    refine (thd_g_fderiv_le hf hs w y).trans ?_
    rw [hK]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc C * (Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖w‖)))
        ≤ C * ((Real.exp c * Real.exp (-(c * ‖a‖))) * Real.exp (-(c * ‖w‖))) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = C * Real.exp c * (Real.exp (-(c * ‖a‖)) * Real.exp (-(c * ‖w‖))) := by ring
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun y' : Pos => fderiv ℝ (f s) (y', w) (w, 0))
    (s := Metric.closedBall a ‖a - b‖) (x := a) (y := b) (fun y _ => hdiff y) hb (convex_closedBall a _)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev])
  have e1 : ‖fderiv ℝ (f s) (a, w) (w, 0) - fderiv ℝ (f s) (b, w) (w, 0)‖ ≤ K * ‖a - b‖ := by
    rw [norm_sub_rev (fderiv ℝ (f s) (a, w) (w, 0)), norm_sub_rev a b]
    exact key
  rw [hK] at e1
  exact e1

/-- Integrability of `q ↦ <K(q.1), e> fderiv (f s) (x - q.1, q.2) (w q)` for a weight `w` of linear growth. -/
lemma thd_DD_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x e : Pos)
    {w : Phase → Phase} (hw : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hwb : ∀ q : Phase, ‖w q‖ ≤ M * (‖q.2‖ + 1)) :
    Integrable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (w q)) := by
  have hc := hf.c_pos
  have hC := hf.C_pos.le
  have hmeas : Measurable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (w q)) :=
    ((thd_k_kernel_measurable.comp measurable_fst).inner measurable_const).mul (thd_eval_meas s x w hw)
  have hprod : Integrable (fun z : Pos × Pos => thdAx c x z.1 * ((‖z.2‖ + 1) * Real.exp (-(c * ‖z.2‖))))
      (volume.prod volume) :=
    (thd_sq_int hc x).mul_prod (thd_moment_int hc zero_le_one)
  refine Integrable.mono' (hprod.const_mul (C * M * ‖e‖)) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  have hi := thd_W_norm e q
  have hfd := thd_fd_bound_prod hf hs (x - q.1, q.2)
  dsimp only at hfd
  rw [norm_mul]
  calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e‖ * ‖fderiv ℝ (f s) (x - q.1, q.2) (w q)‖
      ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖e‖) * ((C * (Real.exp (-(c * ‖x - q.1‖)) * Real.exp (-(c * ‖q.2‖)))) *
          (M * (‖q.2‖ + 1))) :=
        mul_le_mul hi ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hfd (hwb q) (norm_nonneg _) (mul_nonneg hC (by positivity))))
          (norm_nonneg _) (by positivity)
    _ = (C * M * ‖e‖) * (thdAx c x q.1 * ((‖q.2‖ + 1) * Real.exp (-(c * ‖q.2‖)))) := by
        unfold thdAx; ring

lemma thd_DDx_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x e : Pos) :
    Integrable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)) :=
  thd_DD_int hf hs x e (w := fun q : Phase => (q.2, (0 : Pos))) (measurable_snd.prodMk measurable_const)
    zero_le_one (fun q => by simp)

/-- `|int <K, e> q.2 . grad f| <= C MB |e|` pointwise majorant. -/
lemma thd_mass_le {c : ℝ} (hc : 0 < c) (x : Pos) :
    ∫ q : Phase, thdAx c x q.1 * thdBw c q.2 ≤ thdM c * thdB0 c := by
  have hB0 : 0 ≤ thdB0 c := integral_nonneg fun w => by unfold thdBw; positivity
  have hM : 0 ≤ thdM c := thd_k_M_nonneg c
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod_mul (thdAx c x) (thdBw c)]
  exact mul_le_mul (thd_k_sq_le hc x) le_rfl hB0 hM

/-- Pointwise bound of the integrand of `D`. -/
lemma thd_DD_pt (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x e : Pos) (q : Phase) :
    ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)‖
      ≤ C * ‖e‖ * (thdAx c x q.1 * thdBw c q.2) := by
  have hc := hf.c_pos
  have hC := hf.C_pos.le
  have hi := thd_W_norm e q
  have hfd := thd_fd_bound_prod hf hs (x - q.1, q.2)
  dsimp only at hfd
  have hn : ‖((q.2, (0 : Pos)) : Phase)‖ = ‖q.2‖ := by simp
  rw [norm_mul]
  calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e‖ * ‖fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)‖
      ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖e‖) * ((C * (Real.exp (-(c * ‖x - q.1‖)) * Real.exp (-(c * ‖q.2‖)))) * ‖q.2‖) := by
        apply mul_le_mul hi _ (norm_nonneg _) (by positivity)
        have hq : ‖fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)‖ ≤ ‖fderiv ℝ (f s) (x - q.1, q.2)‖ * ‖q.2‖ := by
          have := ContinuousLinearMap.le_opNorm (fderiv ℝ (f s) (x - q.1, q.2)) ((q.2, 0) : Phase)
          rwa [hn] at this
        exact hq.trans (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))
    _ = C * ‖e‖ * (thdAx c x q.1 * thdBw c q.2) := by unfold thdAx thdBw; ring

lemma thd_DD_bound (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x e : Pos) :
    ‖thdDD f s x e‖ ≤ C * (thdM c * thdB0 c) * ‖e‖ := by
  have hc := hf.c_pos
  have hC := hf.C_pos.le
  unfold thdDD
  have hle := norm_integral_le_of_norm_le (thd_k_dom hc (C * ‖e‖) x)
    (Eventually.of_forall fun q => thd_DD_pt hf hs x e q)
  refine hle.trans ?_
  rw [integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left (thd_mass_le hc x) (mul_nonneg hC (norm_nonneg e))
  linarith [hm]

lemma thd_DD_lip (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x x' e : Pos) :
    ‖thdDD f s x e - thdDD f s x' e‖ ≤ thdKD C c * ‖e‖ * ‖x - x'‖ := by
  have hc := hf.c_pos
  have hC := hf.C_pos.le
  have hMB : 0 ≤ thdM c * thdB0 c :=
    mul_nonneg (thd_k_M_nonneg c) (integral_nonneg fun w => by unfold thdBw; positivity)
  have hkey : thdKD C c * ‖e‖ * ‖x - x'‖
      = C * Real.exp c * (thdM c * thdB0 c) * ‖e‖ * ‖x - x'‖
        + 2 * (C * (thdM c * thdB0 c) * ‖e‖ * ‖x - x'‖) := by
    unfold thdKD; ring
  have hP : 0 ≤ C * (thdM c * thdB0 c) * ‖e‖ := by positivity
  by_cases hd : ‖x - x'‖ ≤ 1
  · have hsub : thdDD f s x e - thdDD f s x' e
        = ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)
          - inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x' - q.1, q.2) (q.2, 0) := by
      unfold thdDD
      rw [integral_sub (thd_DDx_int hf hs x e) (thd_DDx_int hf hs x' e)]
    rw [hsub]
    have hle := norm_integral_le_of_norm_le
      (f := fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)
          - inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x' - q.1, q.2) (q.2, 0))
      (thd_k_dom hc (C * Real.exp c * ‖e‖ * ‖x - x'‖) x)
      (Eventually.of_forall fun q => ?_)
    · refine hle.trans ?_
      rw [integral_const_mul]
      have hm := mul_le_mul_of_nonneg_left (thd_mass_le hc x)
        (by positivity : (0:ℝ) ≤ C * Real.exp c * ‖e‖ * ‖x - x'‖)
      have h2 : 0 ≤ 2 * (C * (thdM c * thdB0 c) * ‖e‖ * ‖x - x'‖) := by positivity
      nlinarith [hm, hkey, h2]
    · have hab : ‖(x - q.1) - (x' - q.1)‖ ≤ 1 := by rw [sub_sub_sub_cancel_right]; exact hd
      have hlip := thd_g_lip hf hs q.2 (x - q.1) (x' - q.1) hab
      rw [sub_sub_sub_cancel_right] at hlip
      rw [← mul_sub, norm_mul]
      have hi := thd_W_norm e q
      calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e‖ *
            ‖fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0) - fderiv ℝ (f s) (x' - q.1, q.2) (q.2, 0)‖
          ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖e‖) * (C * Real.exp c * (Real.exp (-(c * ‖x - q.1‖)) * Real.exp (-(c * ‖q.2‖)))
              * ‖q.2‖ * ‖x - x'‖) := mul_le_mul hi hlip (norm_nonneg _) (by positivity)
        _ = (C * Real.exp c * ‖e‖ * ‖x - x'‖) * (thdAx c x q.1 * thdBw c q.2) := by
            unfold thdAx thdBw; ring
  · have hX : 1 ≤ ‖x - x'‖ := le_of_lt (not_le.1 hd)
    have h1 := thd_DD_bound hf hs x e
    have h2 := thd_DD_bound hf hs x' e
    have h3 : ‖thdDD f s x e - thdDD f s x' e‖ ≤ 2 * (C * (thdM c * thdB0 c) * ‖e‖) := by
      linarith [norm_sub_le (thdDD f s x e) (thdDD f s x' e)]
    have h4 : 2 * (C * (thdM c * thdB0 c) * ‖e‖) ≤ 2 * (C * (thdM c * thdB0 c) * ‖e‖ * ‖x - x'‖) := by
      have := mul_le_mul_of_nonneg_left hX hP
      linarith
    have h5 : 0 ≤ C * Real.exp c * (thdM c * thdB0 c) * ‖e‖ * ‖x - x'‖ := by positivity
    linarith [h3, h4, h5, hkey]

end ChaosF.Thd

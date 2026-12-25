module

public import ChaosF.Final.Proofs.ThdM1
public import ChaosF.Final.Proofs.ThdF5
public import ChaosF.Final.Proofs.ThdF4
public import ChaosF.Final.Proofs.ThdK

/-! # Thermal Hessian bound, step M2: the phase-space form of `<E, b>` and its derivative along paths.

* `thd_rep_shift`: `<E_s(x), b> = int K(q.1) . b f_s(x - q.1, q.2) dq` (phase-space form, `K = coulombKernel 1`).
* `thd_path_deriv`: for a `C^1` path `p(tau) = (t(tau), y(tau))` the function
  `tau ↦ int <K(q.1), b> f_{t(tau)}(y(tau) - q.1, q.2) dq` is differentiable, with the derivative under the integral
  (dominated convergence, the domination of `thd_k_*`: `|D f| <= C e^{-c|y|} e^{-c|v|}`, decay moved to `q.1`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- The decay of the density at `y - q1` for `y` near `y0`: `e^{-c|y - q1|} <= e^{c(|y0|+1)} e^{-c|q1|}`. -/
lemma thd_decay {c : ℝ} (hc : 0 < c) {y y0 q1 : Pos} (h : ‖y - y0‖ ≤ 1) :
    Real.exp (-(c * ‖y - q1‖)) ≤ Real.exp (c * (‖y0‖ + 1)) * Real.exp (-(c * ‖q1‖)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : ‖q1‖ - ‖y‖ ≤ ‖q1 - y‖ := norm_sub_norm_le q1 y
  have h2 : ‖y‖ ≤ ‖y - y0‖ + ‖y0‖ := by simpa using norm_add_le (y - y0) y0
  rw [norm_sub_rev] at h1
  nlinarith [hc]

/-- The weight `|<K(q.1), b>| <= |q.1|^(-2) |b|`. -/
lemma thd_W_norm (b : Pos) (q : Phase) :
    ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b‖ ≤ (‖q.1‖ ^ 2)⁻¹ * ‖b‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (thd_k_kernel_norm _) (norm_nonneg _))

/-- The integrand of `<E, b>` in phase space is integrable, with the bound of `thd_E_inner`. -/
lemma thd_rep_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x b : Pos) :
    Integrable (fun p : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) b * f s p) := by
  have hprod : Integrable (fun z : Pos × Pos => ((‖z.1 - x‖ ^ 2)⁻¹ * Real.exp (-(c * ‖z.1‖))) *
      Real.exp (-(c * ‖z.2‖))) (volume.prod volume) :=
    Integrable.mul_prod (thd_sing2_shift hf.c_pos x) (thb_w_integrable hf.c_pos)
  refine Integrable.mono' ((hprod.const_mul (C * ‖b‖))) ?_ (Eventually.of_forall fun p => ?_)
  · have hm : Measurable (fun p : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) b * f s p) :=
      ((thd_Kx_meas x).inner measurable_const).mul (thd_f_cont hf hs).measurable
    exact hm.aestronglyMeasurable
  · rw [norm_mul]
    have h1 : ‖inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) b‖ ≤ (‖p.1 - x‖ ^ 2)⁻¹ * ‖b‖ := by
      have := thd_W_norm b (x - p.1, p.2)
      simpa [norm_sub_rev] using this
    have h3 : ‖f s p‖ ≤ C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖))) := thd_f_bound_prod hf hs p
    calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) b‖ * ‖f s p‖
        ≤ ((‖p.1 - x‖ ^ 2)⁻¹ * ‖b‖) * (C * (Real.exp (-(c * ‖p.1‖)) * Real.exp (-(c * ‖p.2‖)))) :=
          mul_le_mul h1 h3 (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (norm_nonneg _))
      _ = (C * ‖b‖) * (((‖p.1 - x‖ ^ 2)⁻¹ * Real.exp (-(c * ‖p.1‖))) * Real.exp (-(c * ‖p.2‖))) := by ring

/-- **Phase-space form of the field**: `<E_s(x), b> = int K(q.1).b f_s(x - q.1, q.2) dq`. -/
theorem thd_rep_shift (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x b : Pos) :
    inner ℝ (E f s x) b = ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b * f s (x - q.1, q.2) := by
  rw [thd_E_inner hf hs x b]
  have hG := thd_rep_int hf hs x b
  have h1 : ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) b * rho f s y
      = ∫ p : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) b * f s p := by
    rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl, integral_prod _ hG]
    congr 1
    ext y
    rw [rho, ← integral_const_mul]
  rw [h1]
  let e : Phase ≃ᵐ Phase := (MeasurableEquiv.subLeft x).prodCongr (MeasurableEquiv.refl Pos)
  have hmp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure Pos) x).prod
      (MeasurePreserving.id (volume : Measure Pos))
  rw [← hmp.integral_comp' (fun p : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) b * f s p)]
  congr 1
  funext q
  change inner ℝ (CoulombCutoff.coulombKernel 1 (x - (x - q.1))) b * f s (x - q.1, q.2) = _
  rw [sub_sub_cancel]

/-- The derivative of `f` in the joint variables at `(t, z)` in the direction `(a, (v, 0))`. -/
lemma thd_D_bound (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase)
    (a : ℝ) (v : Pos) :
    ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, z) (a, (v, 0))‖
      ≤ (|a| * (‖z.2‖ + C) + ‖v‖) * ‖fderiv ℝ (f t) z‖ := by
  have e1 : ((a, (v, (0 : Pos))) : ℝ × Phase) = a • ((1 : ℝ), (0 : Phase))
      + ((0 : ℝ), ((v : Pos), (0 : Pos))) := by simp
  have hsplit : fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, z) (a, (v, 0))
      = a * fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, z) (1, 0)
        + fderiv ℝ (f t) z (v, 0) := by
    rw [e1, map_add, map_smul, smul_eq_mul, thd_fdf_apply hf ht z (v, 0)]
  have hdt := thd_dt_bound hf ht z
  have hdz : ‖fderiv ℝ (f t) z (v, 0)‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖v‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp [Prod.norm_def]
  rw [hsplit]
  calc ‖a * fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, z) (1, 0) + fderiv ℝ (f t) z (v, 0)‖
      ≤ ‖a * fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, z) (1, 0)‖ + ‖fderiv ℝ (f t) z (v, 0)‖ :=
        norm_add_le _ _
    _ = |a| * ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (t, z) (1, 0)‖ + ‖fderiv ℝ (f t) z (v, 0)‖ := by
        rw [norm_mul, Real.norm_eq_abs]
    _ ≤ |a| * (‖fderiv ℝ (f t) z‖ * (‖z.2‖ + C)) + ‖fderiv ℝ (f t) z‖ * ‖v‖ := by
        gcongr
    _ = (|a| * (‖z.2‖ + C) + ‖v‖) * ‖fderiv ℝ (f t) z‖ := by ring

/-- `F(r) = f r.1 r.2` is differentiable at a point of the window. -/
lemma thd_F_hasFD (hf : ThermalData γ T pad C c f) {r : ℝ × Phase} (hr : r.1 ∈ paddedWindow T pad) :
    HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) (fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) r) r := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hc := hf.smooth.contDiffAt (hopen.mem_nhds (mk_mem_prod hr (mem_univ r.2)))
  exact (hc.differentiableAt (by norm_num)).hasFDerivAt

/-- **Path derivative**: along a `C^1` path `p(tau) = (t(tau), y(tau))` in the window, the integral
`int <K(q.1), b> f_{t}(y - q.1, q.2) dq` is differentiable at `tau0`, with the derivative under the integral. -/
theorem thd_pathD (hf : ThermalData γ T pad C c f) {p p' : ℝ → ℝ × Pos} {τ0 δ L : ℝ} (b : Pos)
    (hδ : 0 < δ) (hL0 : 0 ≤ L)
    (hin : ∀ τ ∈ Metric.ball τ0 δ, (p τ).1 ∈ paddedWindow T pad)
    (hd : ∀ τ ∈ Metric.ball τ0 δ, HasDerivAt p (p' τ) τ)
    (hball : ∀ τ ∈ Metric.ball τ0 δ, ‖(p τ).2 - (p τ0).2‖ ≤ 1)
    (hLb : ∀ τ ∈ Metric.ball τ0 δ, ‖(p' τ).1‖ ≤ L ∧ ‖(p' τ).2‖ ≤ L) :
    HasDerivAt (fun τ : ℝ => ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b *
        f (p τ).1 ((p τ).2 - q.1, q.2))
      (∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b *
        fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) ((p τ0).1, ((p τ0).2 - q.1, q.2)) ((p' τ0).1, ((p' τ0).2, 0)))
      τ0 := by
  have hc := hf.c_pos
  have hCpos := hf.C_pos
  have hτ0 : τ0 ∈ Metric.ball τ0 δ := Metric.mem_ball_self hδ
  have hτ0' : τ0 ∈ Metric.ball τ0 δ := hτ0
  set y0 := (p τ0).2 with hy0
  set K0 : ℝ := (C * Real.exp (c * (‖y0‖ + 1)) * L) * ‖b‖ with hK0
  set Bnd : Phase → ℝ := fun q => K0 * (((‖q.1‖ ^ 2)⁻¹ * Real.exp (-(c * ‖q.1‖))) *
      ((‖q.2‖ + (C + 1)) * Real.exp (-(c * ‖q.2‖)))) with hBnd
  have hK0nn : 0 ≤ K0 := by
    rw [hK0]; exact mul_nonneg (mul_nonneg (mul_nonneg hCpos.le (Real.exp_pos _).le) hL0) (norm_nonneg _)
  have hBint : Integrable Bnd := by
    have h1 := (thd_sq0_int hc).mul_prod (thd_moment_int hc (K := C + 1) (by linarith [hCpos]))
    have h2 : Integrable (fun q : Phase => (‖q.1‖ ^ 2)⁻¹ * Real.exp (-(c * ‖q.1‖)) *
        ((‖q.2‖ + (C + 1)) * Real.exp (-(c * ‖q.2‖)))) := by
      rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl]
      exact h1
    exact h2.const_mul K0
  -- the integrand and its derivative
  set G : ℝ → Phase → ℝ := fun τ q => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b *
    f (p τ).1 ((p τ).2 - q.1, q.2) with hG
  set G' : ℝ → Phase → ℝ := fun τ q => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b *
    fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) ((p τ).1, ((p τ).2 - q.1, q.2)) ((p' τ).1, ((p' τ).2, 0)) with hG'
  have hWm : Measurable fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b :=
    (thd_k_kernel_measurable.comp measurable_fst).inner measurable_const
  -- domination of the derivative
  have hdom : ∀ τ ∈ Metric.ball τ0 δ, ∀ q : Phase, ‖G' τ q‖ ≤ Bnd q := by
    intro τ hτ q
    have hp1 := hin τ hτ
    obtain ⟨hL1, hL2⟩ := hLb τ hτ
    have hD := thd_D_bound hf hp1 ((p τ).2 - q.1, q.2) (p' τ).1 (p' τ).2
    have hdec := thd_decay hc (hball τ hτ) (q1 := q.1)
    have hfb' : ‖fderiv ℝ (f (p τ).1) ((p τ).2 - q.1, q.2)‖ ≤
        C * Real.exp (c * (‖y0‖ + 1)) * (Real.exp (-(c * ‖q.1‖)) * Real.exp (-(c * ‖q.2‖))) := by
      refine (thd_fd_bound_prod hf hp1 ((p τ).2 - q.1, q.2)).trans ?_
      calc C * (Real.exp (-(c * ‖((p τ).2 - q.1, q.2).1‖)) * Real.exp (-(c * ‖((p τ).2 - q.1, q.2).2‖)))
          ≤ C * ((Real.exp (c * (‖y0‖ + 1)) * Real.exp (-(c * ‖q.1‖))) * Real.exp (-(c * ‖q.2‖))) := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact mul_le_mul_of_nonneg_right hdec (Real.exp_pos _).le
        _ = _ := by ring
    have ha : |(p' τ).1| * (‖q.2‖ + C) + ‖(p' τ).2‖ ≤ L * (‖q.2‖ + (C + 1)) := by
      have h1 : |(p' τ).1| ≤ L := by simpa [Real.norm_eq_abs] using hL1
      have h2 : |(p' τ).1| * (‖q.2‖ + C) ≤ L * (‖q.2‖ + C) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : L * (‖q.2‖ + (C + 1)) = L * (‖q.2‖ + C) + L := by ring
      linarith
    calc ‖G' τ q‖ = ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b‖ *
          ‖fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) ((p τ).1, ((p τ).2 - q.1, q.2)) ((p' τ).1, ((p' τ).2, 0))‖ := by
          rw [hG', norm_mul]
      _ ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖b‖) * ((|(p' τ).1| * (‖q.2‖ + C) + ‖(p' τ).2‖) * ‖fderiv ℝ (f (p τ).1) ((p τ).2 - q.1, q.2)‖) :=
          mul_le_mul (thd_W_norm b q) (by simpa using hD) (norm_nonneg _) (by positivity)
      _ ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖b‖) * ((L * (‖q.2‖ + (C + 1))) *
            (C * Real.exp (c * (‖y0‖ + 1)) * (Real.exp (-(c * ‖q.1‖)) * Real.exp (-(c * ‖q.2‖))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul ha hfb' (by positivity) (by positivity)
      _ = Bnd q := by
          rw [hBnd, hK0]; ring
  -- the integrand at the base point is integrable
  have hBint0 : Integrable (fun q : Phase => C * Real.exp (c * (‖y0‖ + 1)) * ‖b‖ *
      (((‖q.1‖ ^ 2)⁻¹ * Real.exp (-(c * ‖q.1‖))) * Real.exp (-(c * ‖q.2‖)))) := by
    have h1 := (thd_sq0_int hc).mul_prod (thb_w_integrable hc)
    rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl]
    exact h1.const_mul _
  have hmeasG : ∀ τ ∈ Metric.ball τ0 δ, Measurable (G τ) := by
    intro τ hτ
    have hm2 : Measurable (fun q : Phase => f (p τ).1 ((p τ).2 - q.1, q.2)) :=
      (thd_f_cont hf (hin τ hτ)).measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    exact hWm.mul hm2
  have hcontfd : ContinuousOn (fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2))
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by norm_num)
  have hmapc : Continuous (fun q : Phase => ((p τ0).1, ((p τ0).2 - q.1, q.2))) :=
    continuous_const.prodMk ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have hmapw : ∀ q : Phase, ((p τ0).1, ((p τ0).2 - q.1, q.2)) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) :=
    fun q => mk_mem_prod (hin τ0 hτ0) (mem_univ _)
  have hfdc : Continuous (fun q : Phase => fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2)
      ((p τ0).1, ((p τ0).2 - q.1, q.2))) :=
    hcontfd.comp_continuous hmapc hmapw
  have hF'm : AEStronglyMeasurable (G' τ0) volume := by
    have : Measurable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b *
        fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) ((p τ0).1, ((p τ0).2 - q.1, q.2)) ((p' τ0).1, ((p' τ0).2, 0))) :=
      hWm.mul (hfdc.clm_apply continuous_const).measurable
    exact this.aestronglyMeasurable
  have hF_meas : ∀ᶠ τ in 𝓝 τ0, AEStronglyMeasurable (G τ) volume :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds τ0 hδ) (fun τ hτ => (hmeasG τ hτ).aestronglyMeasurable)
  have hF_int : Integrable (G τ0) volume := by
    refine Integrable.mono' hBint0 (hmeasG τ0 hτ0).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have hz := thd_f_bound_prod hf (hin τ0 hτ0) ((p τ0).2 - q.1, q.2)
    have hdec := thd_decay hc (y := (p τ0).2) (y0 := (p τ0).2) (q1 := q.1) (by simp)
    have hW := thd_W_norm b q
    simp only [hG, norm_mul]
    calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b‖ * ‖f (p τ0).1 ((p τ0).2 - q.1, q.2)‖
        ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖b‖) * (C * (Real.exp (-(c * ‖(p τ0).2 - q.1‖)) * Real.exp (-(c * ‖q.2‖)))) :=
          mul_le_mul hW (by simpa using hz) (norm_nonneg _) (by positivity)
      _ ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖b‖) * (C * ((Real.exp (c * (‖(p τ0).2‖ + 1)) * Real.exp (-(c * ‖q.1‖))) *
            Real.exp (-(c * ‖q.2‖)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hCpos.le
          exact mul_le_mul_of_nonneg_right hdec (Real.exp_pos _).le
      _ = _ := by ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := G) (F' := G')
    (x₀ := τ0) (s := Metric.ball τ0 δ) (bound := Bnd) (Metric.ball_mem_nhds τ0 hδ) hF_meas hF_int hF'm
    (Filter.Eventually.of_forall fun q τ hτ => hdom τ hτ q) hBint
    (Filter.Eventually.of_forall fun q τ hτ => by
      have hp1 := hin τ hτ
      have hr1 : HasDerivAt (fun u => (p u).1) (p' τ).1 τ :=
        (hasFDerivAt_fst (p := p τ)).comp_hasDerivAt τ (hd τ hτ)
      have hr2' : HasDerivAt (fun u => (p u).2) (p' τ).2 τ :=
        (hasFDerivAt_snd (p := p τ)).comp_hasDerivAt τ (hd τ hτ)
      have hr2 : HasDerivAt (fun u => (p u).2 - q.1) (p' τ).2 τ := hr2'.sub_const q.1
      have hr : HasDerivAt (fun u => ((p u).1, ((p u).2 - q.1, q.2))) ((p' τ).1, ((p' τ).2, 0)) τ :=
        hr1.prodMk (hr2.prodMk (hasDerivAt_const τ q.2))
      have hFd := (thd_F_hasFD hf (r := ((p τ).1, ((p τ).2 - q.1, q.2))) hp1).comp_hasDerivAt τ hr
      exact hFd.const_mul (inner ℝ (CoulombCutoff.coulombKernel 1 q.1) b))
  exact hmain.2

end ChaosF.Thd

module

public import ThermalChaos.Infra.Torus.Prelude
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The compactly supported Newton kernel and its regular Laplacian.

Provenance (Part E copy): from Part C `VPFPChaos/Infra/Torus/Cutoff.lean` (read-only source); namespace `VPFPChaos.Torus` changed to `ThermalChaos.Torus`, Part C imports replaced by the Part E prelude and geometry. Declarations: newtonCut, newtonCut_contDiff, newtonCut_one, newtonCut_zero, localNewton, localSource, localNewton_zero, localNewton_near, localNewton_contDiffAt, newtonCut_deriv_eq, newtonCut_dderiv_eq, newtonCut_dderiv_small, newtonCut_dderiv_large, localSource_small, localSource_large, localSource_contDiff, grad_norm_sq, sqrt_base, lap_norm, grad_norm_length, localNewton_deriv, localNewton_dderiv, localNewton_laplacian, newtonCut_deriv_small, newtonCut_deriv_large, radial_mass, localSource_integral, localSource_integrable, localNewton_integrable.
-/

@[expose] public section

namespace ThermalChaos.Torus

open CoulombCutoff InnerProductSpace MeasureTheory Set Real
open scoped Topology ENNReal

/-- A cutoff that is one through radius 1/8 and vanishes from radius 1/4. -/
noncomputable def newtonCut (r : ℝ) : ℝ := Real.smoothTransition (2-8*r)

theorem newtonCut_contDiff {n : ℕ∞} : ContDiff ℝ n newtonCut := by
  unfold newtonCut
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem newtonCut_one {r : ℝ} (hr : r ≤ 1/8) : newtonCut r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem newtonCut_zero {r : ℝ} (hr : 1/4 ≤ r) : newtonCut r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The singular part on the covering Euclidean space. -/
noncomputable def localNewton (x : Pos) : ℝ := newtonCut ‖x‖/‖x‖

/-- The nonsingular part of the distributional Laplacian on the cover. -/
noncomputable def localSource (x : Pos) : ℝ :=
  deriv (deriv newtonCut) ‖x‖ / ‖x‖

theorem localNewton_zero {x : Pos} (hx : 1/4 ≤ ‖x‖) : localNewton x = 0 := by
  simp [localNewton,newtonCut_zero hx]

theorem localNewton_near {x : Pos} (hx : ‖x‖ ≤ 1/8) : localNewton x = ‖x‖⁻¹ := by
  simp [localNewton,newtonCut_one hx,one_div]

theorem localNewton_contDiffAt {n : ℕ∞} {x : Pos} (hx : x ≠ 0) :
    ContDiffAt ℝ n localNewton x := by
  have hN : ContDiffAt ℝ n (fun y : Pos => ‖y‖) x := contDiffAt_id.norm ℝ hx
  exact (newtonCut_contDiff.contDiffAt.comp x hN).div hN (norm_ne_zero_iff.mpr hx)

private theorem newtonCut_deriv_eq {r k : ℝ} (h : newtonCut =ᶠ[𝓝 r] fun _ => k) :
    deriv newtonCut =ᶠ[𝓝 r] fun _ => 0 := by
  filter_upwards [h.deriv] with s hs
  exact hs.trans (hasDerivAt_const s k).deriv

private theorem newtonCut_dderiv_eq {r k : ℝ} (h : newtonCut =ᶠ[𝓝 r] fun _ => k) :
    deriv (deriv newtonCut) =ᶠ[𝓝 r] fun _ => 0 := by
  filter_upwards [(newtonCut_deriv_eq h).deriv] with s hs
  exact hs.trans (hasDerivAt_const s (0:ℝ)).deriv

theorem newtonCut_dderiv_small {r : ℝ} (hr : r < 1/8) :
    deriv (deriv newtonCut) r = 0 := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply newtonCut_dderiv_eq (k := 1)
  filter_upwards [Iio_mem_nhds hr] with s hs
  exact newtonCut_one (le_of_lt hs)

theorem newtonCut_dderiv_large {r : ℝ} (hr : 1/4 < r) :
    deriv (deriv newtonCut) r = 0 := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply newtonCut_dderiv_eq (k := 0)
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact newtonCut_zero (le_of_lt hs)

theorem localSource_small {x : Pos} (hx : ‖x‖ < 1/8) : localSource x = 0 := by
  simp [localSource,newtonCut_dderiv_small hx]

theorem localSource_large {x : Pos} (hx : 1/4 < ‖x‖) : localSource x = 0 := by
  simp [localSource,newtonCut_dderiv_large hx]

theorem localSource_contDiff {n : ℕ∞} : ContDiff ℝ n localSource := by
  have hD₁ : ContDiff ℝ (n+1) (deriv newtonCut) :=
    newtonCut_contDiff.deriv'
  have hD₂ : ContDiff ℝ n (deriv (deriv newtonCut)) := hD₁.deriv'
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0:Pos)‖ < (1:ℝ)/8 by norm_num)] with y hy
    exact localSource_small hy
  · have hN : ContDiffAt ℝ n (fun y : Pos => ‖y‖) x := contDiffAt_id.norm ℝ hx
    exact (hD₂.contDiffAt.comp x hN).div hN (norm_ne_zero_iff.mpr hx)

private theorem grad_norm_sq (x : Pos) : gradient (fun y : Pos => ‖y‖^2) x = (2 : ℝ) • x := by
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  change HasFDerivAt (fun y : Pos => ‖y‖^2) ((2 : ℝ) • innerSL ℝ x) x
  simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt

private theorem sqrt_base : (fun y : Pos => ‖y‖) = fun y => Real.sqrt (‖y‖^2) := by
  funext y
  rw [Real.sqrt_sq (norm_nonneg y)]

private theorem lap_norm {x : Pos} (hx : x ≠ 0) :
    Laplacian.laplacian (fun y : Pos => ‖y‖) x = 2/‖x‖ := by
  let f := fun y : Pos => ‖y‖^2
  let g := fun r : ℝ => r^(1/2:ℝ)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfp : 0 < f x := by dsimp [f]; positivity
  have hf : ContDiffAt ℝ 2 f x := (contDiff_norm_sq ℝ).contDiffAt
  have hg : ContDiffAt ℝ 2 g (f x) := contDiffAt_id.rpow_const_of_ne hfp.ne'
  have he : (fun y : Pos => ‖y‖) = fun y => g (f y) := by
    funext y
    dsimp [g,f]
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg y)]
  rw [he,occ_laplacian_comp hf hg,occ_laplacian_norm_sq,grad_norm_sq]
  simp only [g,Real.deriv_rpow_const',deriv_const_mul_field,Real.deriv_rpow_const,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  change (1/2:ℝ)*(‖x‖^2)^((1/2:ℝ)-1)*6 +
    (1/2:ℝ)*(((1/2:ℝ)-1)*(‖x‖^2)^((1/2:ℝ)-1-1))*(2*‖x‖)^2 = _
  rw [← Real.rpow_natCast_mul hr.le,← Real.rpow_natCast_mul hr.le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp; ring

private theorem grad_norm_length {x : Pos} (hx : x ≠ 0) :
    ‖gradient (fun y : Pos => ‖y‖) x‖ = 1 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hD : HasDerivAt Real.sqrt (1/(2*‖x‖)) (‖x‖^2) := by
    simpa only [Real.sqrt_sq (norm_nonneg x)] using
      Real.hasDerivAt_sqrt (show ‖x‖^2 ≠ 0 by positivity)
  have hN := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h := hD.comp_hasFDerivAt x hN
  rw [sqrt_base]
  have hG : HasGradientAt (fun y : Pos => Real.sqrt (‖y‖^2)) ((‖x‖)⁻¹ • x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [map_smul]
    change HasFDerivAt _ ((‖x‖)⁻¹ • innerSL ℝ x) x
    convert h using 1
    · rfl
    · rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
      congr 1
      ring
  rw [hG.gradient,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  exact inv_mul_cancel₀ hr.ne'

private theorem localNewton_deriv {r : ℝ} (hr : r ≠ 0) :
    deriv (fun s => newtonCut s/s) r = deriv newtonCut r/r - newtonCut r/r^2 := by
  have h := ((newtonCut_contDiff (n := 1)).differentiable (by norm_num) r).hasDerivAt
  have hdiv := h.div (hasDerivAt_id r) hr
  change HasDerivAt (fun s => newtonCut s/s)
    ((deriv newtonCut r*r-newtonCut r*1)/r^2) r at hdiv
  rw [hdiv.deriv]
  field_simp

private theorem localNewton_dderiv {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s => newtonCut s/s)) r =
      deriv (deriv newtonCut) r/r - 2*deriv newtonCut r/r^2 + 2*newtonCut r/r^3 := by
  have he : deriv (fun s => newtonCut s/s) =ᶠ[𝓝 r]
      (fun s => deriv newtonCut s/s - newtonCut s/s^2) := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hr] with s hs
    exact localNewton_deriv hs
  have h₁ := ((newtonCut_contDiff (n := 1)).differentiable (by norm_num) r).hasDerivAt
  have hcd : ContDiff ℝ ((1 : WithTop ℕ∞)+1) newtonCut := newtonCut_contDiff
  have hn : ContDiff ℝ 1 (deriv newtonCut) := hcd.deriv'
  have h₂ := (hn.differentiable (by norm_num) r).hasDerivAt
  have hsub := (h₂.div (hasDerivAt_id r) hr).sub
    (h₁.div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr))
  change HasDerivAt (fun s => deriv newtonCut s/s-newtonCut s/s^2) _ r at hsub
  rw [he.deriv_eq, hsub.deriv]
  simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
  field_simp; ring

/-- The ordinary Laplacian away from the singularity is the smooth source. -/
theorem localNewton_laplacian {x : Pos} (hx : x ≠ 0) :
    Laplacian.laplacian localNewton x = localSource x := by
  let f := fun y : Pos => ‖y‖
  let g := fun s : ℝ => newtonCut s/s
  have hr := norm_pos_iff.mpr hx
  have hf : ContDiffAt ℝ 2 f x := contDiffAt_id.norm ℝ hx
  have hg : ContDiffAt ℝ 2 g (f x) :=
    newtonCut_contDiff.contDiffAt.div contDiffAt_id hr.ne'
  change Laplacian.laplacian (fun y => g (f y)) x = _
  rw [occ_laplacian_comp hf hg]
  change deriv (fun s => newtonCut s/s) ‖x‖ * Laplacian.laplacian f x +
    deriv (deriv (fun s => newtonCut s/s)) ‖x‖ * ‖gradient f x‖^2 = _
  rw [localNewton_deriv hr.ne',localNewton_dderiv hr.ne',lap_norm hx,grad_norm_length hx]
  unfold localSource
  field_simp; ring


private theorem newtonCut_deriv_small {r : ℝ} (hr : r < 1/8) : deriv newtonCut r = 0 := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply newtonCut_deriv_eq (k := 1)
  filter_upwards [Iio_mem_nhds hr] with s hs
  exact newtonCut_one (le_of_lt hs)

private theorem newtonCut_deriv_large {r : ℝ} (hr : 1/4 < r) : deriv newtonCut r = 0 := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply newtonCut_deriv_eq (k := 0)
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact newtonCut_zero (le_of_lt hs)

private theorem radial_mass : (∫ s in Ioi (0:ℝ), s*deriv (deriv newtonCut) s) = 1 := by
  let F := fun s : ℝ => s*deriv (deriv newtonCut) s
  let G := fun s : ℝ => s*deriv newtonCut s - newtonCut s
  have hd : ContDiff ℝ ((0 : WithTop ℕ∞)+1+1) newtonCut := newtonCut_contDiff
  have hF : Continuous F := continuous_id.mul hd.deriv'.deriv'.continuous
  have hZ (s : ℝ) (hs : s ∉ Ioc (0:ℝ) 1) : F s = 0 := by
    change ¬ (0 < s ∧ s ≤ 1) at hs
    rcases le_or_gt s 0 with h|h
    · simp [F,newtonCut_dderiv_small (show s < 1/8 by linarith)]
    · have hs' : 1 < s := lt_of_not_ge (fun hs' => hs ⟨h,hs'⟩)
      simp [F,newtonCut_dderiv_large (show 1/4 < s by linarith)]
  have hInt : (∫ s in (0:ℝ)..1, F s) = G 1 - G 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hF.intervalIntegrable 0 1)
    intro s _
    have h₁ := ((newtonCut_contDiff (n := 1)).differentiable (by norm_num) s).hasDerivAt
    have hd' : ContDiff ℝ ((1 : WithTop ℕ∞)+1) newtonCut := newtonCut_contDiff
    have h₂ := (hd'.deriv'.differentiable (by norm_num) s).hasDerivAt
    have hG := (((hasDerivAt_id s).mul h₂).sub h₁)
    change HasDerivAt G (1*deriv newtonCut s + s*deriv (deriv newtonCut) s - deriv newtonCut s) s at hG
    simpa [F] using hG
  have hEq : (∫ s in Ioi (0:ℝ), F s) = ∫ s in (0:ℝ)..1, F s := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ s, s ∉ Ioi (0:ℝ) → F s = 0 from fun s hs => hZ s
        (fun hh => hs hh.1)),intervalIntegral.integral_of_le zero_le_one,
      setIntegral_eq_integral_of_forall_compl_eq_zero hZ]
  change (∫ s in Ioi (0:ℝ), F s) = 1
  rw [hEq,hInt]
  norm_num [G,newtonCut_zero (show (1:ℝ)/4 ≤ 1 by norm_num),
    newtonCut_deriv_large (show (1:ℝ)/4 < 1 by norm_num),
    newtonCut_one (show (0:ℝ) ≤ 1/8 by norm_num)]

/-- The regularized Laplacian carries the entire Coulomb flux, namely 4π. -/
theorem localSource_integral : (∫ x : Pos, localSource x) = 4*Real.pi := by
  let f := fun s : ℝ => deriv (deriv newtonCut) s / s
  change (∫ x : Pos, f ‖x‖) = _
  rw [integral_fun_norm_addHaar volume f,finrank_euclideanSpace_fin]
  have hI : (∫ s in Ioi (0:ℝ), s^(3-1:ℕ) • f s) =
      ∫ s in Ioi (0:ℝ), s*deriv (deriv newtonCut) s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hp : 0 < s := hs
    dsimp [f]
    field_simp
  rw [hI,radial_mass]
  change (3:ℕ) • ((volume : Measure Pos).real (Metric.ball 0 1) • (1:ℝ)) = _
  rw [Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  simp only [mul_one,nsmul_eq_mul,smul_eq_mul]
  ring

theorem localSource_integrable : Integrable localSource := by
  apply (localSource_contDiff (n := 0)).continuous.integrable_of_hasCompactSupport
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Pos) 1) isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have he : localSource x ≠ 0 := hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact he (localSource_large (by linarith))

theorem localNewton_integrable : Integrable localNewton := by
  let B := Metric.ball (0:Pos) 1
  have hm : Measurable localNewton := by
    unfold localNewton newtonCut
    have hS : Measurable (fun x : Pos => Real.smoothTransition (2-8*‖x‖)) :=
      Real.smoothTransition.continuous.measurable.comp (by fun_prop)
    fun_prop
  have hB : IntegrableOn (fun x : Pos => ‖x‖^(-(1:ℝ))) B :=
    integrableOn_rpow_norm_ball (by norm_num) one_pos
  have hEq : localNewton = B.indicator localNewton := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      apply localNewton_zero
      have : ¬ ‖x‖ < 1 := by simpa [B,Metric.mem_ball,dist_zero_right] using hx
      linarith only [le_of_not_gt this]
  conv_lhs => rw [hEq]
  apply (integrable_indicator_iff measurableSet_ball).2
  apply Integrable.mono hB hm.aestronglyMeasurable
  filter_upwards with x
  rw [localNewton,Real.rpow_neg_one]
  have hC : 0 ≤ newtonCut ‖x‖ := Real.smoothTransition.nonneg _
  have hC' : newtonCut ‖x‖ ≤ 1 := Real.smoothTransition.le_one _
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hC (norm_nonneg _)),
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact (div_le_div_of_nonneg_right hC' (norm_nonneg _)).trans_eq (one_div _)

end ThermalChaos.Torus

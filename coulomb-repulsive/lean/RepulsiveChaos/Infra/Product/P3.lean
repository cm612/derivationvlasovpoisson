module

public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set CoulombCutoff
open scoped ENNReal

/-- Co-moving position secant for two characteristics with the same initial position.
No bound on the absolute velocities or differentiability of the flow in its initial mark
is necessary. -/
theorem local_position_secant (a b C : ℝ) (hab : a < b) (hC : 0 ≤ C)
    (hsmall : C*(b-a)^2 ≤ 1/4)
    (X V Acc : ℝ → Pos) (hX0 : X a = 0)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a b, HasDerivAt V (Acc t) t)
    (hAcc : ∀ t ∈ Icc a b, ‖Acc t‖ ≤ C*‖X t‖) :
    (b-a)/2*‖V a‖ ≤ ‖X b‖ := by
  have hI : (Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  have hXc : ContinuousOn (fun t => ‖X t‖) (Icc a b) :=
    (fun t ht => (hX t ht).continuousAt.continuousWithinAt.norm)
  have hVc : ContinuousOn (fun t => ‖V t‖) (Icc a b) :=
    (fun t ht => (hV t ht).continuousAt.continuousWithinAt.norm)
  obtain ⟨tx, htx, htxmax⟩ := isCompact_Icc.exists_isMaxOn hI hXc
  obtain ⟨tv, htv, htvmax⟩ := isCompact_Icc.exists_isMaxOn hI hVc
  let Mx := ‖X tx‖
  let Mv := ‖V tv‖
  have hMx0 : 0 ≤ Mx := norm_nonneg _
  have hMv0 : 0 ≤ Mv := norm_nonneg _
  have hMx : ∀ t ∈ Icc a b, ‖X t‖ ≤ Mx := fun t ht => htxmax ht
  have hMv : ∀ t ∈ Icc a b, ‖V t‖ ≤ Mv := fun t ht => htvmax ht
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hxbound : Mx ≤ (b-a)*Mv := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := X) (f' := V) (s := Icc a b)
      (fun t ht => (hX t ht).hasDerivWithinAt) hMv (convex_Icc a b) ha htx
    rw [hX0,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr htx.1)] at h
    exact h.trans (by nlinarith [htx.2])
  have hvbound : ∀ t ∈ Icc a b, ‖V t-V a‖ ≤ (b-a)*C*Mx := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := V) (f' := Acc) (s := Icc a b)
      (fun u hu => (hV u hu).hasDerivWithinAt)
      (fun u hu => (hAcc u hu).trans (mul_le_mul_of_nonneg_left (hMx u hu) hC))
      (convex_Icc a b) ha ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC hMx0)])
  have hMv' : Mv ≤ ‖V a‖+(b-a)*C*Mx := by
    have h := norm_sub_le (V tv-V a) (-V a)
    rw [norm_neg,show V tv-V a-(-V a)=V tv by abel] at h
    exact h.trans (by linarith [hvbound tv htv])
  have hMv'' : Mv ≤ 2*‖V a‖ := by
    have hx := mul_le_mul_of_nonneg_left hxbound (show 0 ≤ (b-a)*C by positivity)
    have hs := mul_le_mul_of_nonneg_right hsmall hMv0
    nlinarith
  let Y := fun t : ℝ => X t - (t-a) • V a
  have hY : ∀ t ∈ Icc a b, HasDerivAt Y (V t-V a) t := by
    intro t ht
    have hs := (((hasDerivAt_id t).sub_const a).smul_const (V a))
    change HasDerivAt (X - fun y => (y-a) • V a) (V t-V a) t
    simpa using (hX t ht).sub hs
  have hdev := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Y) (f' := fun t => V t-V a) (s := Icc a b)
    (fun t ht => (hY t ht).hasDerivWithinAt) hvbound (convex_Icc a b) ha hb
  have hYa : Y a = 0 := by simp [Y,hX0]
  rw [hYa,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab.le)] at hdev
  have hd : ‖Y b‖ ≤ (b-a)/2*‖V a‖ := by
    have hx := mul_le_mul_of_nonneg_left hxbound (show 0 ≤ (b-a)^2*C by positivity)
    have hvs := mul_le_mul_of_nonneg_left hMv'' (show 0 ≤ (b-a)^3*C by positivity)
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2*(b-a)*‖V a‖ by positivity)
    nlinarith
  have hh := norm_sub_le (X b) (Y b)
  have heq : X b-Y b = (b-a) • V a := by dsimp [Y]; abel
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab.le)] at hh
  linarith

/-- Spatial slice integrability and its uniform upper bound, using only the assumed
joint density regularity. -/
theorem repulsive_density_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (f t) ∧
    (∀ z, 0 ≤ f t z ∧ f t z ≤ C*Real.exp (-(c*‖z.2‖))) ∧
    (∀ x, Integrable (fun v : Pos => f t (x,v))) ∧
    (∀ x, 0 ≤ spatialDensity f t x ∧
      spatialDensity f t x ≤ C*∫ v : Pos, Real.exp (-(c*‖v‖))) := by
  have hc : ContDiff ℝ 4 (f t) := by
    rw [← contDiffOn_univ]
    apply hf.smooth.comp (t := paddedWindow T pad ×ˢ (univ : Set Phase))
      (contDiff_const.prodMk contDiff_id).contDiffOn
    intro z hz
    exact ⟨ht,Set.mem_univ _⟩
  have hdec : ∀ z, 0 ≤ f t z ∧ f t z ≤ C*Real.exp (-(c*‖z.2‖)) := by
    intro z
    have h := hf.density_derivatives t ht z 0 (by omega)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
    refine ⟨(hf.positive t ht z).le,h.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hf.C_pos.le
    have hs := mul_nonneg hf.c_pos.le (norm_nonneg z.1)
    linarith
  have hint : ∀ x, Integrable (fun v : Pos => f t (x,v)) := by
    intro x
    refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C)
      (hc.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hf.positive t ht (x,v))]
    exact (hdec (x,v)).2
  refine ⟨hc,hdec,hint,?_⟩
  intro x
  refine ⟨integral_nonneg (fun v => (hdec (x,v)).1),?_⟩
  unfold spatialDensity
  rw [← integral_const_mul]
  exact integral_mono (hint x) ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C)
    (fun v => (hdec (x,v)).2)

/-- Reference field is differentiable from the density, so the printed
fderiv bound in the data can legitimately be turned into a Lipschitz bound. -/
theorem repulsive_field_lipschitz {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ∀ x y, ‖E f t x-E f t y‖ ≤ C*‖x-y‖ := by
  obtain ⟨hc,hdec,hint,hρ⟩ := repulsive_density_bounds hf ht
  let I := ∫ v : Pos, Real.exp (-(c*‖v‖))
  have hI : 0 ≤ I := integral_nonneg (fun v => (Real.exp_pos _).le)
  have hC0 : 0 ≤ C := hf.C_pos.le
  have hnorm : ∀ v x y : Pos, |f t (x,v)-f t (y,v)| ≤
      C*Real.exp (-(c*‖v‖))*‖x-y‖ := by
    intro v x y
    let S := {z : Phase | z.2 = v}
    have hS : Convex ℝ S := by
      intro p hp q hq a b ha hb hab
      change p.2 = v at hp
      change q.2 = v at hq
      change a • p.2 + b • q.2 = v
      rw [hp,hq,← add_smul,hab,one_smul]
    have hder : ∀ z ∈ S, ‖fderiv ℝ (f t) z‖ ≤ C*Real.exp (-(c*‖v‖)) := by
      intro z hz
      have h := hf.density_derivatives t ht z 1 (by omega)
      rw [norm_iteratedFDeriv_one] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hf.C_pos.le
      change z.2 = v at hz
      rw [hz]
      nlinarith [mul_nonneg hf.c_pos.le (norm_nonneg z.1)]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hc.differentiable (by norm_num) z) hder hS
      (show (y,v) ∈ S from rfl) (show (x,v) ∈ S from rfl)
    simpa [Real.norm_eq_abs,Prod.norm_def] using h
  have hρlip : ∀ x y, |spatialDensity f t x-spatialDensity f t y| ≤ C*I*‖x-y‖ := by
    intro x y
    unfold spatialDensity
    rw [← integral_sub (hint x) (hint y),← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le
      ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul (C*‖x-y‖))
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]; linarith [hnorm v x y])
    rw [integral_const_mul] at h
    change _ ≤ C*(∫ v : Pos, Real.exp (-(c*‖v‖)))*‖x-y‖
    linarith
  have hρi : Integrable (spatialDensity f t) := (hf.probability t ht).1.integral_prod_left
  have hρH : ∀ x y, |spatialDensity f t x-spatialDensity f t y| ≤
      2*C*I*‖x-y‖^(1/2 : ℝ) := by
    intro x y
    by_cases hz : x = y
    · simp [hz]
    have hpos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    by_cases hxy : ‖x-y‖ ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge hpos hxy (show (1/2 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      refine (hρlip x y).trans ?_
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ C*I by positivity)
      nlinarith [mul_nonneg (show 0 ≤ C*I by positivity) (Real.rpow_nonneg (norm_nonneg (x-y)) (1/2 : ℝ))]
    · have h := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) (show 0 ≤ (1/2 : ℝ) by norm_num)
      have hxy' : |spatialDensity f t x-spatialDensity f t y| ≤ 2*C*I := by
        have h1 := hρ x; have h2 := hρ y
        have hx := h1.2; have hy := h2.2
        change _ ≤ C*I at hx hy
        exact abs_le.mpr ⟨by linarith [h1.1,h2.1],by linarith [h1.1,h2.1]⟩
      exact hxy'.trans (by nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*C*I by exact mul_nonneg (by positivity) hI)])
  obtain ⟨K,_,hK⟩ := kernelConv_C1_holder (α := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hE : ContDiff ℝ 1 (E f t) := by
    change ContDiff ℝ 1 (selfField 1 f t)
    rw [selfField_eq_kernelConv]
    apply (hK 1 (spatialDensity f t) (C*I) (2*C*I) hρi (fun x => ?_) hρH).1
    rw [abs_of_nonneg (hρ x).1]
    exact (hρ x).2
  intro x y
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hE.differentiable (by norm_num) z)
    (fun z _ => ?_) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have h := hf.field_score_derivatives t ht (z,0) 1 (by omega)
  rw [norm_iteratedFDeriv_one] at h
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h

noncomputable def spatialBallConstant : ℝ :=
  1 + (volume (Metric.closedBall (0 : Pos) 1)).toReal

theorem spatialBallConstant_pos : 0 < spatialBallConstant := by
  unfold spatialBallConstant; positivity

theorem spatial_ball_bound (x : Pos) (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) ≤ ENNReal.ofReal (spatialBallConstant*r^3) := by
  have hfin : volume (Metric.closedBall (0 : Pos) 1) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  rw [Measure.addHaar_closedBall' volume x hr]
  have he : Module.finrank ℝ Pos = 3 := by simp [Pos,CoulombCutoff.Pos]
  rw [he, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold spatialBallConstant; linarith

theorem reference_continuous {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad) :
    Continuous (φ s t) := by
  rw [← continuousOn_univ]
  exact hφ.joint_continuous.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ _ => ⟨hs,ht,Set.mem_univ _⟩)

theorem reference_position_secant {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : RepulsiveData T pad C c f)
    (hφ : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (hts : t < s) (hsmall : C*(s-t)^2 ≤ 1/4) (x v v' : Pos) :
    (s-t)/2*‖v-v'‖ ≤ ‖(φ s t (x,v)).1-(φ s t (x,v')).1‖ := by
  let X := fun a => (φ a t (x,v)).1-(φ a t (x,v')).1
  let V := fun a => (φ a t (x,v)).2-(φ a t (x,v')).2
  let Acc := fun a => E f a (φ a t (x,v)).1-E f a (φ a t (x,v')).1
  have hI : ∀ a ∈ Icc t s, a ∈ paddedWindow T pad := by
    intro a ha
    exact ⟨ht.1.trans_le ha.1,ha.2.trans_lt hs.2⟩
  have hX0 : X t = 0 := by simp [X,hφ.self t ht]
  have hV0 : V t = v-v' := by simp [V,hφ.self t ht]
  have hx : ∀ a ∈ Icc t s, HasDerivAt X (V a) a := by
    intro a ha
    have h1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v))
    have h2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v'))
    exact h1.sub h2
  have hv : ∀ a ∈ Icc t s, HasDerivAt V (Acc a) a := by
    intro a ha
    have h1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v))
    have h2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v'))
    exact h1.sub h2
  have ha : ∀ a ∈ Icc t s, ‖Acc a‖ ≤ C*‖X a‖ := fun a ha =>
    repulsive_field_lipschitz hf (hI a ha) _ _
  have h := local_position_secant t s C hts hf.C_pos.le hsmall X V Acc hX0 hx hv ha
  rwa [hV0] at h

/-- Probability of a spatial ball at one time, uniform in its centre. -/
theorem repulsive_position_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x : Pos) (r : ℝ) (hr : 0 < r) :
    initialMeasure (f t) {z | ‖x-z.1‖ ≤ r} ≤ ENNReal.ofReal
      (C*(∫ v : Pos, Real.exp (-(c*‖v‖)))*spatialBallConstant*r^3) := by
  obtain ⟨hc,hdec,hint,hρ⟩ := repulsive_density_bounds hf ht
  let S := Metric.closedBall x r
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hset : {z : Phase | ‖x-z.1‖ ≤ r} = Prod.fst ⁻¹' S := by
    ext z
    simp [S,Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
  rw [hset, initialMeasure, withDensity_apply _ (hS.preimage measurable_fst)]
  rw [← lintegral_indicator (hS.preimage measurable_fst)]
  have hm : Measurable ((Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z))) :=
    hc.continuous.measurable.ennreal_ofReal.indicator (hS.preimage measurable_fst)
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,
    lintegral_prod _ hm.aemeasurable]
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c*‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  let M := C*∫ v : Pos, Real.exp (-(c*‖v‖))
  have hM : 0 ≤ M := mul_nonneg hf.C_pos.le hI
  have hfibre : ∀ y : Pos, (∫⁻ v : Pos,
      (Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z)) (y,v)) ≤
        S.indicator (fun _ => ENNReal.ofReal M) y := by
    intro y
    by_cases hy : y ∈ S
    · have hh : (fun v : Pos => (Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z)) (y,v)) =
        (fun v : Pos => ENNReal.ofReal (f t (y,v))) := by
          funext v; exact Set.indicator_of_mem (show (y,v) ∈ Prod.fst ⁻¹' S from hy) _
      rw [hh, Set.indicator_of_mem hy]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint y) (Filter.Eventually.of_forall
        (fun v => (hdec (y,v)).1))]
      exact ENNReal.ofReal_le_ofReal (hρ y).2
    · simp [Set.indicator,hy]
  refine (lintegral_mono hfibre).trans ?_
  rw [lintegral_indicator hS, lintegral_const]
  simp only [Measure.restrict_apply_univ]
  have h := mul_le_mul_right (spatial_ball_bound x r hr.le) (ENNReal.ofReal M)
  rw [← ENNReal.ofReal_mul hM] at h
  convert h using 1; simp [M,mul_assoc,mul_comm,mul_left_comm]

/-- For fixed first position the fibre of a two-time close encounter lies in a ball.
No upper bound on either absolute velocity is used. -/
theorem reference_joint_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : RepulsiveData T pad C c f)
    (hφ : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (hts : t < s) (hsmall : C*(s-t)^2 ≤ 1/4) (z : Phase) (y r : ℝ)
    (hy : 0 < y) (hr : 0 < r) :
    initialMeasure (f t)
      {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
      ENNReal.ofReal (64*C*spatialBallConstant^2*(y^3*r^3/(s-t)^3)) := by
  obtain ⟨hc,hdec,_,_⟩ := repulsive_density_bounds hf ht
  let S := {z' : Phase | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r}
  have hcont := reference_continuous hφ ht hs
  have hS : MeasurableSet S := (measurableSet_le
      (measurable_const.sub measurable_fst).norm measurable_const).inter
      (measurableSet_le (measurable_const.sub (measurable_fst.comp hcont.measurable)).norm measurable_const)
  let Q := Metric.closedBall z.1 y
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  let B := fun x : Pos => {v : Pos | (x,v) ∈ S}
  have hfibre : ∀ x, volume (B x) ≤ Q.indicator
      (fun _ => ENNReal.ofReal (spatialBallConstant*(4*r/(s-t))^3)) x := by
    intro x
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx]
      by_cases he : (B x).Nonempty
      · obtain ⟨v0,hv0⟩ := he
        have hsub : B x ⊆ Metric.closedBall v0 (4*r/(s-t)) := by
          intro v hv
          have h1 := reference_position_secant hf hφ ht hs hts hsmall x v v0
          have h2 : ‖(φ s t (x,v)).1-(φ s t (x,v0)).1‖ ≤ 2*r := by
            have hs0 : ‖(φ s t z).1-(φ s t (x,v0)).1‖ ≤ r := hv0.2
            have hs1 : ‖(φ s t z).1-(φ s t (x,v)).1‖ ≤ r := hv.2
            have htri := norm_sub_le ((φ s t (x,v)).1-(φ s t z).1)
              (-((φ s t z).1-(φ s t (x,v0)).1))
            rw [norm_neg,show ((φ s t (x,v)).1-(φ s t z).1)-
                (-((φ s t z).1-(φ s t (x,v0)).1)) =
                  (φ s t (x,v)).1-(φ s t (x,v0)).1 by abel,
              norm_sub_rev (φ s t (x,v)).1 (φ s t z).1] at htri
            linarith
          rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ (sub_pos.mpr hts)]
          linarith
        exact (measure_mono hsub).trans (spatial_ball_bound _ _ (by positivity))
      · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]; exact bot_le
    · rw [Set.indicator_of_notMem hx]
      have heq : B x = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hh : x ∈ Q := by
          rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
          exact hv.1
        exact hx hh
      simp [heq]
  have hvol : (volume : Measure Phase) S ≤
      ENNReal.ofReal (spatialBallConstant^2*y^3*(4*r/(s-t))^3) := by
    rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,
      Measure.prod_apply hS]
    refine (lintegral_mono hfibre).trans ?_
    rw [lintegral_indicator hQ,lintegral_const,Measure.restrict_apply_univ]
    have h := mul_le_mul_right (spatial_ball_bound z.1 y hy.le)
      (ENNReal.ofReal (spatialBallConstant*(4*r/(s-t))^3))
    have hnonneg : 0 ≤ spatialBallConstant*(4*r/(s-t))^3 := by
      have := spatialBallConstant_pos
      positivity
    rw [← ENNReal.ofReal_mul hnonneg] at h
    simpa [Q,pow_two,mul_assoc,mul_comm,mul_left_comm] using h
  have hC0 := hf.C_pos.le
  have hfc : ∀ z', f t z' ≤ C := by
    intro z'
    refine (hdec z').2.trans ?_
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hf.c_pos.le (norm_nonneg z'.2)))
    simpa using mul_le_mul_of_nonneg_left h hC0
  change initialMeasure (f t) S ≤ _
  rw [initialMeasure,withDensity_apply _ hS]
  calc ∫⁻ z in S, ENNReal.ofReal (f t z) ∂volume ≤
      ∫⁻ _z in S, ENNReal.ofReal C ∂volume :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hfc z)
    _ = ENNReal.ofReal C*volume S := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal
        (spatialBallConstant^2*y^3*(4*r/(s-t))^3) := mul_le_mul_right hvol _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC0]; congr 1; field_simp; ring

theorem two_time_mass_proof (T pad C c : ℝ) :
    ∃ B u₀ : ℝ, 0 < B ∧ 0 < u₀ ∧
      ∀ (f : ℝ → Phase → ℝ), RepulsiveData T pad C c f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      (∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
        (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
          CoulombCutoff.initialMeasure (f s)) →
      ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3)) := by
  let I := ∫ v : Pos, Real.exp (-(c*‖v‖))
  let B := 1 + |C| *(|I| *spatialBallConstant+64*spatialBallConstant^2)
  let u0 := (4*(|C| +1))⁻¹
  have hK := spatialBallConstant_pos
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hu0 : 0 < u0 := by dsimp [u0]; positivity
  refine ⟨B,u0,hB0,hu0,?_⟩
  intro f hf φ hφ hpush t ht s hs hts hlag z y r hy hr
  have htlt : t < s := by linarith
  have hC0 := hf.C_pos.le
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hB1 : C*I*spatialBallConstant ≤ B := by
    dsimp [B]
    rw [abs_of_nonneg hC0,abs_of_nonneg hI0]
    have h := mul_nonneg hC0 (show 0 ≤ 64*spatialBallConstant^2 by positivity)
    nlinarith
  have hB2 : 64*C*spatialBallConstant^2 ≤ B := by
    dsimp [B]
    rw [abs_of_nonneg hC0,abs_of_nonneg hI0]
    have h := mul_nonneg hC0 (show 0 ≤ I*spatialBallConstant by positivity)
    nlinarith
  have hsmall : C*(s-t)^2 ≤ 1/4 := by
    have h0 : 0 < s-t := hts
    have h : s-t ≤ (4*(C+1))⁻¹ := by simpa [u0,abs_of_nonneg hC0] using hlag
    rw [← one_div, le_div_iff₀ (by positivity)] at h
    have h1 : s-t ≤ 1 := by
      have h2 := mul_nonneg hC0 hts.le
      nlinarith
    have h2 : C*(s-t) ≤ 1/4 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C*(s-t) by positivity)
    nlinarith
  let S := {z' : Phase | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r}
  let P := initialMeasure (f t)
  have h1 : P S ≤ ENNReal.ofReal (B*y^3) := by
    refine (measure_mono (show S ⊆ {z' : Phase | ‖z.1-z'.1‖ ≤ y} from fun _ h => h.1)).trans ?_
    refine (repulsive_position_mass hf ht z.1 y hy).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right hB1 (show 0 ≤ y^3 by positivity)
    exact hh
  have h2 : P S ≤ ENNReal.ofReal (B*r^3) := by
    let A := {w : Phase | ‖(φ s t z).1-w.1‖ ≤ r}
    have hA : MeasurableSet A := measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const
    have hm := (reference_continuous hφ ht hs).measurable
    have hsub : S ⊆ φ s t ⁻¹' A := fun z' hz' => hz'.2
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hm hA, show P.map (φ s t) = initialMeasure (f s) from hpush t ht s hs]
    refine (repulsive_position_mass hf hs (φ s t z).1 r hr).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB1 (by positivity))
  have h3 : P S ≤ ENNReal.ofReal (B*(y^3*r^3/(s-t)^3)) :=
    (reference_joint_mass hf hφ ht hs htlt hsmall z y r hy hr).trans <|
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB2 (by positivity))
  change P S ≤ _
  rw [mul_min_of_nonneg _ _ hB0.le, mul_min_of_nonneg _ _ hB0.le,
    ENNReal.ofReal_min, ENNReal.ofReal_min]
  exact le_min (le_min h1 h2) h3

end RepulsiveChaos

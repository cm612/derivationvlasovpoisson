module

public import ChaosF.Final.Proofs.ThdF3

/-! # Thermal potential, F4: the potential as a integral over the phase space, integrability and
domination bounds used for the joint differentiation. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- Moment bound: `(‖w‖+K) exp(-c‖w‖)` is integrable on `Pos`. -/
lemma thd_moment_int {c : ℝ} (hc : 0 < c) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun w : Pos => (‖w‖ + K) * Real.exp (-(c * ‖w‖))) := by
  have hg : Integrable (fun w : Pos => (2 / c + K) * Real.exp (-((c / 2) * ‖w‖))) :=
    (thb_w_integrable (half_pos hc)).const_mul (2 / c + K)
  refine hg.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact (by fun_prop : Measurable fun w : Pos => (‖w‖ + K) * Real.exp (-(c * ‖w‖))).aestronglyMeasurable
  · have hr0 : 0 ≤ ‖w‖ := norm_nonneg w
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    set r := ‖w‖ with hr
    set a := (c / 2) * r with ha_def
    have ha0 : 0 ≤ a := mul_nonneg (by linarith) hr0
    have hE : 0 < Real.exp (-a) := Real.exp_pos _
    have hx : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hprod1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have hae : a * Real.exp (-a) ≤ 1 := by
      calc a * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) := mul_le_mul_of_nonneg_right hx hE.le
        _ = 1 := hprod1
    have hr2 : r = (2 / c) * a := by rw [ha_def]; field_simp
    have hcr : Real.exp (-(c * r)) = Real.exp (-a) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; rw [ha_def]; ring
    have hle : Real.exp (-(c * r)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have hc2 : 0 ≤ 2 / c := by positivity
    have h1 : r * Real.exp (-(c * r)) ≤ (2 / c) * Real.exp (-a) := by
      rw [hcr, hr2]
      calc (2 / c) * a * (Real.exp (-a) * Real.exp (-a))
          = (2 / c) * (a * Real.exp (-a)) * Real.exp (-a) := by ring
        _ ≤ (2 / c) * 1 * Real.exp (-a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hae hc2) hE.le
        _ = (2 / c) * Real.exp (-a) := by ring
    have h2 : K * Real.exp (-(c * r)) ≤ K * Real.exp (-a) := mul_le_mul_of_nonneg_left hle hK
    have hfin : (r + K) * Real.exp (-(c * r)) = r * Real.exp (-(c * r)) + K * Real.exp (-(c * r)) := by ring
    rw [hfin]
    have : (2 / c + K) * Real.exp (-a) = (2 / c) * Real.exp (-a) + K * Real.exp (-a) := by ring
    rw [this]
    linarith

/-- The integrand of the potential is integrable on the phase space. -/
lemma thd_int_pot (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    (x : Pos) : Integrable (fun p : Phase => ‖p.1‖⁻¹ * f t (x - p.1, p.2)) := by
  have hprod : Integrable (fun z : Pos × Pos => (‖z.1‖⁻¹ * Real.exp (-(c * ‖z.1‖))) * Real.exp (-(c * ‖z.2‖)))
      (volume.prod volume) :=
    Integrable.mul_prod (thd_sing0_int hc) (thb_w_integrable hc)
  have hdom := hprod.const_mul (C * Real.exp (c * ‖x‖))
  refine Integrable.mono' hdom ?_ (Eventually.of_forall fun p => ?_)
  · exact ((measurable_fst.norm.inv).mul ((thd_f_cont hf ht).measurable.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
  · have hf1 := thd_f_bound_prod hf ht (x - p.1, p.2)
    dsimp only at hf1
    have hsh := thd_exp_shift hc.le x p.1
    have hinv : 0 ≤ ‖p.1‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg hinv]
    calc ‖p.1‖⁻¹ * ‖f t (x - p.1, p.2)‖
        ≤ ‖p.1‖⁻¹ * (C * (Real.exp (-(c * ‖x - p.1‖)) * Real.exp (-(c * ‖p.2‖)))) :=
          mul_le_mul_of_nonneg_left hf1 hinv
      _ ≤ ‖p.1‖⁻¹ * (C * ((Real.exp (c * ‖x‖) * Real.exp (-(c * ‖p.1‖))) * Real.exp (-(c * ‖p.2‖)))) := by
          apply mul_le_mul_of_nonneg_left _ hinv
          apply mul_le_mul_of_nonneg_left _ hf.C_pos.le
          exact mul_le_mul_of_nonneg_right hsh (Real.exp_pos _).le
      _ = (C * Real.exp (c * ‖x‖)) * ((‖p.1‖⁻¹ * Real.exp (-(c * ‖p.1‖))) * Real.exp (-(c * ‖p.2‖))) := by
          ring

/-- The potential as an integral over the phase space (`x ↦ x - y` substitution and Fubini). -/
lemma thd_pot_eq (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    (x : Pos) : pot f t x = ∫ p : Phase, ‖p.1‖⁻¹ * f t (x - p.1, p.2) := by
  have hint := thd_int_pot hf ht hc x
  have h1 : ∫ y : Pos, ‖x - y‖⁻¹ * rho f t y = ∫ y : Pos, ‖y‖⁻¹ * rho f t (x - y) := by
    have := integral_sub_left_eq_self (fun y : Pos => ‖y‖⁻¹ * rho f t (x - y)) volume x
    simpa [sub_sub_cancel] using this
  have h2 : ∀ y : Pos, ‖y‖⁻¹ * rho f t (x - y) = ∫ v : Pos, ‖y‖⁻¹ * f t (x - y, v) := fun y => by
    unfold rho
    exact (integral_const_mul _ _).symm
  unfold pot
  rw [h1]
  simp only [h2]
  exact (integral_prod (fun p : Phase => ‖p.1‖⁻¹ * f t (x - p.1, p.2)) hint).symm

/-- Measurability of the spatial derivative of the density along the shifted phase point. -/
lemma thd_fd_meas (t : ℝ) (x : Pos) :
    Measurable (fun p : Phase => fderiv ℝ (f t) (x - p.1, p.2)) :=
  (measurable_fderiv ℝ (f t)).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)

/-- The pointwise domination of the weighted spatial derivative, uniformly for `‖x - x0‖ ≤ 1`. -/
lemma thd_fd_dom (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    {x x0 : Pos} (hx : ‖x - x0‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K) (p : Phase) :
    ‖p.1‖⁻¹ * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + K)) ≤
      (C * Real.exp (c * (‖x0‖ + 1))) * ((‖p.1‖⁻¹ * Real.exp (-(c * ‖p.1‖))) *
        ((‖p.2‖ + K) * Real.exp (-(c * ‖p.2‖)))) := by
  have hfd := thd_fd_bound_prod hf ht (x - p.1, p.2)
  dsimp only at hfd
  have hsh := thd_exp_shift hc.le x p.1
  have hnx : ‖x‖ ≤ ‖x0‖ + 1 := by
    have := norm_sub_norm_le x x0
    linarith
  have hx' : Real.exp (c * ‖x‖) ≤ Real.exp (c * (‖x0‖ + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnx hc.le)
  have hE1 : Real.exp (-(c * ‖x - p.1‖)) ≤ Real.exp (c * (‖x0‖ + 1)) * Real.exp (-(c * ‖p.1‖)) :=
    hsh.trans (mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le)
  have hmid : ‖fderiv ℝ (f t) (x - p.1, p.2)‖ ≤
      C * ((Real.exp (c * (‖x0‖ + 1)) * Real.exp (-(c * ‖p.1‖))) * Real.exp (-(c * ‖p.2‖))) :=
    hfd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE1 (Real.exp_pos _).le) hf.C_pos.le)
  have hinv : 0 ≤ ‖p.1‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hK2 : 0 ≤ ‖p.2‖ + K := add_nonneg (norm_nonneg _) hK
  calc ‖p.1‖⁻¹ * (‖fderiv ℝ (f t) (x - p.1, p.2)‖ * (‖p.2‖ + K))
      ≤ ‖p.1‖⁻¹ * ((C * ((Real.exp (c * (‖x0‖ + 1)) * Real.exp (-(c * ‖p.1‖))) *
          Real.exp (-(c * ‖p.2‖)))) * (‖p.2‖ + K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hK2) hinv
    _ = (C * Real.exp (c * (‖x0‖ + 1))) * ((‖p.1‖⁻¹ * Real.exp (-(c * ‖p.1‖))) *
        ((‖p.2‖ + K) * Real.exp (-(c * ‖p.2‖)))) := by ring

lemma thd_dom_int {c C : ℝ} (hc : 0 < c) (x0 : Pos) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun p : Phase => (C * Real.exp (c * (‖x0‖ + 1))) * ((‖p.1‖⁻¹ * Real.exp (-(c * ‖p.1‖))) *
        ((‖p.2‖ + K) * Real.exp (-(c * ‖p.2‖))))) :=
  ((Integrable.mul_prod (thd_sing0_int hc) (thd_moment_int hc hK)).const_mul _)

/-- Integrability of a measurable weighted spatial derivative, from the domination above. -/
lemma thd_fd_int_gen (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    {x0 : Pos} {K : ℝ} (hK : 0 ≤ K) (G : Phase → ℝ) (hG : Measurable G)
    (hGb : ∀ p : Phase, ‖G p‖ ≤ ‖p.1‖⁻¹ * (‖fderiv ℝ (f t) (x0 - p.1, p.2)‖ * (‖p.2‖ + K))) :
    Integrable G :=
  Integrable.mono' (thd_dom_int hc x0 hK) hG.aestronglyMeasurable
    (Eventually.of_forall fun p => (hGb p).trans (thd_fd_dom hf ht hc (by simp) hK p))

end ChaosF.Thd

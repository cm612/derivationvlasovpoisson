module

public import RieszChaos.ProofsB.Dense.RadialEnvelope

/-! # Double Coulomb convolution from separation and volume distortion -/

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Filter
open scoped ENNReal

private theorem dense_two_factor_envelope {d R a b : ℝ}
    (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hsep : R ≤ (d+a)+(d+b)) :
    ((d+a)^2 * (d+b)^2)⁻¹ ≤
      9 * (denseRadialEnvelope R a + denseRadialEnvelope R b) := by
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (hxy : x ≤ y) (hs : R ≤ (d+x)+(d+y)) :
      ((d+x)^2*(d+y)^2)⁻¹ ≤ 9*denseRadialEnvelope R x := by
    have hx₁ : x ≤ d+x := by linarith
    have hx₂ : R+x ≤ 3*(d+y) := by linarith
    have h₁ := pow_le_pow_left₀ hx.le hx₁ 2
    have h₂ := pow_le_pow_left₀ (add_pos hR hx).le hx₂ 2
    have h := mul_le_mul h₁ h₂ (sq_nonneg (R+x)) (sq_nonneg (d+x))
    unfold denseRadialEnvelope
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [h]
  have hne (x : ℝ) : 0 ≤ denseRadialEnvelope R x := by
    unfold denseRadialEnvelope
    positivity
  rcases le_total a b with hab | hba
  · have H := aux ha hb hab hsep
    linarith [hne b]
  · have H := aux hb ha hba (by linarith)
    rw [mul_comm ((d+b)^2) ((d+a)^2)] at H
    linarith [hne a]

/-- The bounded-compression change of variables is the only map regularity
needed. Separation can be proved independently for the kinetic flow. -/
theorem dense_two_time_convolution (G : Pos → Pos) (hG : Measurable G)
    (C d R : ℝ) (hC : 0 ≤ C) (hd : 0 < d) (hR : 0 < R)
    (hMap : Measure.map G (volume : Measure Pos) ≤ ENNReal.ofReal C • volume)
    (hsep : ∀ᵐ z ∂(volume : Measure Pos), R ≤ (d+‖z‖)+(d+‖G z‖)) :
    (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2*(d+‖G z‖)^2)⁻¹)) ≤
      ENNReal.ofReal (36*Real.pi*(1+C)/R) := by
  let A : Pos → ℝ := fun z => denseRadialEnvelope R ‖z‖
  have hmeas : Measurable A := by unfold A denseRadialEnvelope; fun_prop
  have hnn (z : Pos) : 0 ≤ A z := by unfold A denseRadialEnvelope; positivity
  have hZ : ∀ᵐ z ∂(volume : Measure Pos), z ≠ 0 := by
    rw [ae_iff]
    rw [show {a : Pos | ¬a ≠ 0} = {0} by ext x; simp]
    exact measure_singleton 0
  have hGZ : ∀ᵐ z ∂(volume : Measure Pos), G z ≠ 0 := by
    have hz : Measure.map G (volume : Measure Pos) {0} = 0 :=
      by simpa using hMap ({0} : Set Pos)
    rw [Measure.map_apply hG (measurableSet_singleton _)] at hz
    rw [ae_iff]
    simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using hz
  have ⟨hI,hInt⟩ := dense_radial_envelope R hR
  have hEval : (∫⁻ z : Pos, ENNReal.ofReal (A z)) = ENNReal.ofReal (4*Real.pi/R) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn)]
    exact congrArg ENNReal.ofReal hInt
  have hComp : (∫⁻ z : Pos, ENNReal.ofReal (A (G z))) ≤
      ENNReal.ofReal C * ∫⁻ z : Pos, ENNReal.ofReal (A z) := by
    rw [← lintegral_map hmeas.ennreal_ofReal hG]
    change _ ≤ ENNReal.ofReal C • (∫⁻ z : Pos, ENNReal.ofReal (A z))
    rw [← lintegral_smul_measure]
    exact lintegral_mono' hMap le_rfl
  calc
    _ ≤ ∫⁻ z : Pos, ENNReal.ofReal 9 *
        (ENNReal.ofReal (A z) + ENNReal.ofReal (A (G z))) := by
      apply lintegral_mono_ae
      filter_upwards [hZ,hGZ,hsep] with z hz hgz hs
      rw [← ENNReal.ofReal_add (hnn z) (hnn (G z)), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (dense_two_factor_envelope hd.le
        (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hgz) hR hs)
    _ = ENNReal.ofReal 9 * ((∫⁻ z : Pos, ENNReal.ofReal (A z)) +
        (∫⁻ z : Pos, ENNReal.ofReal (A (G z)))) := by
      have hsum : Measurable (fun z : Pos => ENNReal.ofReal (A z) + ENNReal.ofReal (A (G z))) :=
        hmeas.ennreal_ofReal.add (hmeas.comp hG).ennreal_ofReal
      rw [lintegral_const_mul _ hsum,
        lintegral_add_left hmeas.ennreal_ofReal]
    _ ≤ ENNReal.ofReal 9 * (ENNReal.ofReal (4*Real.pi/R) +
        ENNReal.ofReal C * ENNReal.ofReal (4*Real.pi/R)) := by
      rw [← hEval]
      exact mul_le_mul' le_rfl (add_le_add_right hComp _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- Unregularized Coulomb-product integral at two distinct endpoints.
The values at the two singular points are irrelevant to the integral. -/
theorem dense_uncut_double_coulomb (x y : Pos) (hxy : x≠y) :
    (∫⁻ z : Pos, ENNReal.ofReal ((‖z-x‖^2*‖z-y‖^2)⁻¹)) ≤
      ENNReal.ofReal (72*Real.pi/‖x-y‖) := by
  let R := ‖x-y‖
  have hR : 0<R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let H (z : Pos) := ENNReal.ofReal (denseRadialEnvelope R ‖z‖)
  have hH : Measurable H := by unfold H denseRadialEnvelope; fun_prop
  have hnonneg (r : ℝ) : 0≤denseRadialEnvelope R r := by unfold denseRadialEnvelope; positivity
  obtain ⟨hI,hInt⟩ := dense_radial_envelope R hR
  have hEval : (∫⁻ z : Pos,H z)=ENNReal.ofReal (4*Real.pi/R) := by
    unfold H
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun z=>hnonneg _),hInt]
  have hne (a : Pos) : ∀ᵐ z ∂(volume : Measure Pos),z≠a := by
    rw [ae_iff]
    rw [show {z : Pos | ¬ z≠a} = {a} by ext z; simp]
    exact measure_singleton a
  calc
    _ ≤ ∫⁻ z : Pos,ENNReal.ofReal 9*(H (z-x)+H (z-y)) := by
      apply lintegral_mono_ae
      filter_upwards [hne x,hne y] with z hx hy
      dsimp only [H]
      rw [← ENNReal.ofReal_add (hnonneg _) (hnonneg _),← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hs : R≤‖z-x‖+‖z-y‖ := by
        have h := norm_add_le (x-z) (z-y)
        simpa only [sub_add_sub_cancel,norm_sub_rev x z] using h
      simpa only [zero_add] using dense_two_factor_envelope (d:=0) le_rfl
        (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
        hR (by simpa only [zero_add] using hs)
    _ = _ := by
      have hM (a : Pos) : Measurable (fun z : Pos=>H (z-a)) :=
        hH.comp (measurable_id.sub measurable_const)
      have hSum : Measurable (fun z : Pos=>H (z-x)+H (z-y)) := (hM x).add (hM y)
      rw [lintegral_const_mul _ hSum,lintegral_add_left (hM x)]
      rw [lintegral_sub_right_eq_self H x,lintegral_sub_right_eq_self H y,hEval]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end RieszChaos.Proofs

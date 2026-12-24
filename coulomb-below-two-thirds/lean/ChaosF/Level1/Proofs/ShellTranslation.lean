module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Metric
open CoulombCutoff (Pos)
open scoped ENNReal

namespace ChaosF.Proofs

theorem shell_ball_int (r : ℝ) (hr : 0<r) :
    ∫ _x in ball (0:Pos) r,(1:ℝ)=4*Real.pi*r^3/3 := by
  have h := CoulombCutoff.integral_rpow_norm_ball (s:=0) (r:=r) (by norm_num) hr
  simpa [Real.rpow_natCast] using h

theorem shell_inv_int (r : ℝ) (hr : 0<r) :
    ∫ x in ball (0:Pos) r,‖x‖⁻¹=2*Real.pi*r^2 := by
  have h := CoulombCutoff.integral_rpow_norm_ball (s:=1) (r:=r) (by norm_num) hr
  simp only [Real.rpow_neg (norm_nonneg _),Real.rpow_one] at h
  norm_num [Real.rpow_natCast] at h
  linarith

theorem shell_inv_integrable (r : ℝ) (hr : 0<r) :
    IntegrableOn (fun x : Pos=>‖x‖⁻¹) (ball 0 r) := by
  simpa [Real.rpow_neg (norm_nonneg _),Real.rpow_one] using
    CoulombCutoff.integrableOn_rpow_norm_ball (s:=1) (r:=r) (by norm_num) hr

theorem shell_rpow_le_one_add (a p : ℝ) (ha : 0≤a) (hp : 0≤p) (hp1 : p≤1) : a^p≤1+a := by
  by_cases h : a≤1
  · exact (Real.rpow_le_rpow ha h hp).trans (by rw [Real.one_rpow];linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hp1).trans (by rw [Real.rpow_one];linarith)

theorem shell_uniform_norm (σ C₀ ε z : ℝ) (hσ : 0<σ ∧ σ<1) (hC₀ : 0≤C₀) (hz : 0<z)
    (D : Pos→Pos) (hsupp : ∀ x,2*z<‖x‖→D x=0)
    (hD : ∀ x, ‖D x‖ ≤ C₀*z^(-(2:ℝ))*(if z=ε then (‖x‖/z)^(1-σ) else 1)) :
    ∀ x,‖D x‖≤2*C₀/(z^2) := by
  intro x
  by_cases hx : 2*z<‖x‖
  · rw [hsupp x hx,norm_zero];positivity
  have hx' : ‖x‖/z≤2 := (div_le_iff₀ hz).2 (by linarith)
  have hpow : (if z=ε then (‖x‖/z)^(1-σ) else 1)≤2 := by
    split_ifs
    · calc _≤(2:ℝ)^(1-σ) := Real.rpow_le_rpow (by positivity) hx' (by linarith [hσ.2])
        _≤(2:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hσ.1])
        _=2 := Real.rpow_one 2
    · norm_num
  calc ‖D x‖≤C₀*z^(-(2:ℝ))*(if z=ε then (‖x‖/z)^(1-σ) else 1) := hD x
    _ ≤ C₀*z^(-(2:ℝ))*2 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [Real.rpow_neg hz.le,Real.rpow_two];ring

theorem shell_far_diff (σ C₀ ε z d : ℝ) (hσ : 0<σ ∧ σ<1) (hC₀ : 0≤C₀) (hz : 0<z)
    (hd : 0≤d) (D : Pos→Pos)
    (hDif : ∀ x,x≠0→DifferentiableAt ℝ D x)
    (hDer : ∀ x,x≠0→‖fderiv ℝ D x‖≤C₀*z^(-(3:ℝ))*(1+(if z=ε then (z/‖x‖)^σ else 0)))
    (x y : Pos) (hx : 2*d<‖x‖) (hxy : ‖x-y‖≤d) :
    ‖D x-D y‖≤2*C₀/(z^3)*d*(1+z/‖x‖) := by
  have hx0 : 0<‖x‖ := by linarith
  let S := ball x (‖x‖/2)
  have hS (w : Pos) (hw : w∈S) : ‖x‖/2<‖w‖ := by
    have hw' : ‖w-x‖<‖x‖/2 := by simpa [S,Metric.mem_ball,dist_eq_norm] using hw
    have h := norm_sub_norm_le x w
    rw [norm_sub_rev] at h
    linarith
  have hne (w : Pos) (hw : w∈S) : w≠0 := norm_pos_iff.mp (by linarith [hS w hw])
  have hB (w : Pos) (hw : w∈S) :
      ‖fderiv ℝ D w‖≤2*C₀/(z^3)*(1+z/‖x‖) := by
    have hw0 : 0<‖w‖ := norm_pos_iff.mpr (hne w hw)
    have hrat : z/‖w‖≤2*z/‖x‖ := by
      rw [div_le_div_iff₀ hw0 hx0]
      nlinarith [mul_le_mul_of_nonneg_left (hS w hw).le hz.le]
    have hsub : (if z=ε then (z/‖w‖)^σ else 0)≤1+2*z/‖x‖ := by
      split_ifs
      · exact (shell_rpow_le_one_add _ _ (by positivity) hσ.1.le hσ.2.le).trans (by linarith)
      · positivity
    calc _ ≤ C₀*z^(-(3:ℝ))*(1+(if z=ε then (z/‖w‖)^σ else 0)) := hDer w (hne w hw)
      _ ≤ C₀*z^(-(3:ℝ))*(2+2*z/‖x‖) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [Real.rpow_neg hz.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast];ring
  have hxS : x∈S := by simp [S,show 0<‖x‖/2 by positivity]
  have hyS : y∈S := by
    simp only [S,Metric.mem_ball,dist_eq_norm]
    rw [norm_sub_rev]
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw=>hDif w (hne w hw)) hB (convex_ball x _) hxS hyS
  rw [norm_sub_rev (D y),norm_sub_rev y] at hmv
  calc _≤(2*C₀/(z^3)*(1+z/‖x‖))*‖x-y‖ := hmv
    _≤(2*C₀/(z^3)*(1+z/‖x‖))*d := mul_le_mul_of_nonneg_left hxy (by positivity)
    _=_ := by ring

theorem shell_translation_majorant_proof (σ : ℝ) (hσ : 0 < σ ∧ σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (C₀ ε z d : ℝ), 0 ≤ C₀ → 0 < ε → ε ≤ z → 0 ≤ d →
      ∀ D : Pos → Pos, Continuous D → (∀ x, 2 * z < ‖x‖ → D x = 0) →
      (∀ x, x ≠ 0 → DifferentiableAt ℝ D x) →
      (∀ x, ‖D x‖ ≤ C₀ * z ^ (-(2 : ℝ)) * (if z = ε then (‖x‖ / z) ^ (1 - σ) else 1)) →
      (∀ x, x ≠ 0 → ‖fderiv ℝ D x‖ ≤
          C₀ * z ^ (-(3 : ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ σ else 0))) →
      ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x - y‖ ≤ d → ‖D x - D y‖ ≤ G x + G y) ∧
        ∫⁻ x, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C * C₀ * min z d) := by
  classical
  refine ⟨300*Real.pi,by positivity,?_⟩
  intro C₀ ε z d hC₀ hε hεz hd D hcont hsupp hDif hD hDer
  have hz := hε.trans_le hεz
  have hnorm := shell_uniform_norm σ C₀ ε z hσ hC₀ hz D hsupp hD
  by_cases hdz : z≤d
  · let G := (ball (0:Pos) (3*z)).indicator (fun _=>(2*C₀/z^2))
    have hGm : Measurable G := measurable_const.indicator measurableSet_ball
    have hG0 : ∀ x,0≤G x := by intro x;unfold G; rw [Set.indicator_apply]; split_ifs <;> positivity
    refine ⟨G,hGm,hG0,?_ ,?_⟩
    · intro x y hxy
      have hpoint (w : Pos) : ‖D w‖≤G w := by
        by_cases hw : w∈ball (0:Pos) (3*z)
        · simpa [G,hw] using hnorm w
        · have hw' : 3*z≤‖w‖ := by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hw
          simp [G,hw,hsupp w (by linarith)]
      exact (norm_sub_le _ _).trans (add_le_add (hpoint x) (hpoint y))
    · have hi : Integrable G volume := (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top)
      rw [←ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hG0)]
      apply ENNReal.ofReal_le_ofReal
      rw [min_eq_left hdz,show G=(ball (0:Pos) (3*z)).indicator (fun _=>(2*C₀/z^2)*1) by simp [G],integral_indicator measurableSet_ball,integral_const_mul,shell_ball_int _ (by positivity)]
      field_simp
      nlinarith [mul_nonneg hC₀ (Real.pi_pos).le]
  by_cases hd0 : d=0
  · subst d
    refine ⟨fun _=>0,measurable_const,by simp,?_,by simp [min_eq_right hz.le]⟩
    intro x y hxy
    have h : x=y := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hxy (norm_nonneg _)))
    simp [h]
  have hdpos : 0<d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hdz' : d<z := lt_of_not_ge hdz
  let H := (ball (0:Pos) (4*d)).indicator (fun _=>2*C₀/z^2)
  let J := (ball (0:Pos) (3*z)).indicator (fun x=>2*C₀/z^3*d*(1+z*‖x‖⁻¹))
  let G := fun x=>H x+J x
  have hH0 : ∀ x,0≤H x := by intro x;unfold H; rw [Set.indicator_apply]; split_ifs <;> positivity
  have hJ0 : ∀ x,0≤J x := by intro x;unfold J; rw [Set.indicator_apply]; split_ifs <;> positivity
  have hHm : Measurable H := measurable_const.indicator measurableSet_ball
  have hJm : Measurable J := by
    apply Measurable.indicator _ measurableSet_ball
    fun_prop
  have hG0 : ∀ x,0≤G x := fun x=>add_nonneg (hH0 x) (hJ0 x)
  refine ⟨G,hHm.add hJm,hG0,?_,?_⟩
  · intro x y hxy
    by_cases hx : ‖x‖≤2*d
    · have hy : ‖y‖≤3*d := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      have hxB : x∈ball (0:Pos) (4*d) := by simpa [Metric.mem_ball,dist_zero_right] using (show ‖x‖<4*d by linarith)
      have hyB : y∈ball (0:Pos) (4*d) := by simpa [Metric.mem_ball,dist_zero_right] using (show ‖y‖<4*d by linarith)
      have hHx : ‖D x‖≤H x := by simpa [H,hxB] using hnorm x
      have hHy : ‖D y‖≤H y := by simpa [H,hyB] using hnorm y
      exact (norm_sub_le _ _).trans (by dsimp [G];linarith [hJ0 x,hJ0 y])
    · by_cases hxB : x∈ball (0:Pos) (3*z)
      · have h := shell_far_diff σ C₀ ε z d hσ hC₀ hz hd D hDif hDer x y (lt_of_not_ge hx) hxy
        have h' : ‖D x-D y‖≤J x := by simpa [J,hxB,div_eq_mul_inv] using h
        dsimp [G]
        linarith [hH0 x,hH0 y,hJ0 y]
      · have hx' : 3*z≤‖x‖ := by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hxB
        have h := norm_sub_norm_le x y
        rw [hsupp x (by linarith),hsupp y (by linarith),sub_self,norm_zero]
        exact add_nonneg (hG0 x) (hG0 y)
  · have hiH : Integrable H volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top)
    have hi1 : IntegrableOn (fun _ : Pos=>(1:ℝ)) (ball 0 (3*z)) := integrableOn_const measure_ball_ne_top
    have hiJ : Integrable J volume :=
      (integrable_indicator_iff measurableSet_ball).mpr ((hi1.add ((shell_inv_integrable _ (by positivity)).const_mul z)).const_mul (2*C₀/z^3*d))
    have hiG : Integrable G volume := by
      have he : G=H+J := by funext x; exact (Pi.add_apply H J x).symm
      rw [he]; exact hiH.add hiJ
    rw [←ofReal_integral_eq_lintegral_ofReal hiG (Filter.Eventually.of_forall hG0)]
    apply ENNReal.ofReal_le_ofReal
    change ∫ x,H x+J x ≤ 300*Real.pi*C₀*min z d
    rw [integral_add hiH hiJ,min_eq_right hdz'.le]
    have hIntH : ∫ x,H x=(2*C₀/z^2)*(4*Real.pi*(4*d)^3/3) := by
      unfold H
      rw [integral_indicator measurableSet_ball,show (fun _ : Pos=>2*C₀/z^2)=(fun _=>2*C₀/z^2*1) by simp,integral_const_mul,shell_ball_int _ (by positivity)]
    have hIntJ : ∫ x,J x=(2*C₀/z^3*d)*(4*Real.pi*(3*z)^3/3+z*(2*Real.pi*(3*z)^2)) := by
      unfold J
      rw [integral_indicator measurableSet_ball,integral_const_mul,integral_add hi1 ((shell_inv_integrable _ (by positivity)).const_mul z),
        integral_const_mul,shell_ball_int _ (by positivity),shell_inv_int _ (by positivity)]
    rw [hIntH,hIntJ]
    have hd2 : d^2≤z^2 := by nlinarith
    have hπ : 0<Real.pi := Real.pi_pos
    have hN : 2*C₀/z^2*(4*Real.pi*(4*d)^3/3)≤(512/3:ℝ)*Real.pi*C₀*d := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (show 0<(z^2:ℝ) by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd2 (show 0≤Real.pi*C₀*d by positivity)]
    have hJ : 2*C₀/z^3*d*(4*Real.pi*(3*z)^3/3+z*(2*Real.pi*(3*z)^2))=108*Real.pi*C₀*d := by field_simp;ring
    rw [hJ]
    nlinarith [mul_nonneg (mul_nonneg hπ.le hC₀) hd]

end ChaosF.Proofs

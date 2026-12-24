module
public import ChaosF.Section6.Proofs.FrozenMeanScoreError
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- Replace the conditional density and score together. The absolute
fine-force test may be taken under the original conditional law:
relative comparability gives (b ≤ 2p). -/
theorem frozen_mean_offset_replace
    (p b : Pos → ℝ) (hp : Measurable p) (hb : Measurable b)
    (hpn : ∀ x, 0 ≤ p x) (hbn : ∀ x, 0 ≤ b x)
    (ε δ C : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hclose : ∀ x, |p x-b x| ≤ ε*b x)
    (D S : Pos → Pos) (S₀ : Pos) (hD : Measurable D) (hS : Measurable S)
    (hSb : ∀ x, D x≠0 → ‖S x‖ ≤ C) (hSδ : ∀ x, D x≠0 → ‖S x-S₀‖ ≤ δ)
    (hI : Integrable (fun x => p x*‖D x‖)) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
    |∫ x, inner ℝ (D x) (S x) ∂μ|  ≤ 
      |∫ x, b x*inner ℝ (D x) S₀|+
        2*(ε*C+δ)*(∫ x, ‖D x‖ ∂μ) := by
  let G := fun x => p x*inner ℝ (D x) (S x)
  let H := fun x => b x*inner ℝ (D x) S₀
  let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
  have hB (x : Pos) : b x ≤ 2*p x := by
    have hh := neg_abs_le (p x-b x)
    nlinarith [hclose x,mul_le_mul_of_nonneg_right hε₁ (hbn x)]
  have hK : 0 ≤ 2*(ε*C+δ) := by positivity
  have hpt (x : Pos) : |G x-H x| ≤ 2*(ε*C+δ)*(p x*‖D x‖) := by
    by_cases hx : D x=0
    · simp only [G,H,hx,inner_zero_left,mul_zero,sub_zero,abs_zero,norm_zero,le_refl]
    · let S' := fun y => if D y=0 then S x else S y
      have hS' (y : Pos) : ‖S' y‖ ≤ C := by unfold S'; split_ifs with hy; exact hSb x hx; exact hSb y hy
      have hSδ' (y : Pos) : ‖S' y-S₀‖ ≤ δ := by unfold S'; split_ifs with hy; exact hSδ x hx; exact hSδ y hy
      have hh := frozen_score_density_error b p D S' S₀ ε δ C hε hδ hC hbn hclose hS' hSδ' x
      simp only [S',if_neg hx] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
        (by positivity)).trans_eq (by ring))
  have hGm : Measurable G := hp.mul (hD.inner hS)
  have hHm : Measurable H := hb.mul (hD.inner measurable_const)
  have hGi : Integrable G := by
    apply (hI.const_mul C).mono' hGm.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖p x * inner ℝ (D x) (S x)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (hpn x),Real.norm_eq_abs]
    by_cases hx : D x=0
    · simp [hx]
    · have hh := (abs_real_inner_le_norm (D x) (S x)).trans
        (mul_le_mul_of_nonneg_left (hSb x hx) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hh (hpn x)).trans_eq (by ring)
  have hdiff : Integrable (G-H) := (hI.const_mul (2*(ε*C+δ))).mono'
    (hGm.sub hHm).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hpt x)
  have hHi : Integrable H := by
    convert hGi.sub hdiff using 1
    funext x
    change H x=G x-(G x-H x)
    ring
  have hDens (f : Pos → ℝ) : (∫ x, f x ∂μ) = ∫ x, p x * f x := by
    rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (μ:=volume)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (ENNReal.ofReal (p x)).toReal • f x = p x*f x
    rw [ENNReal.toReal_ofReal (hpn x),smul_eq_mul]
  change |∫ x, inner ℝ (D x) (S x) ∂μ| ≤ |∫ x, H x|+2*(ε*C+δ)*(∫ x, ‖D x‖ ∂μ)
  rw [hDens,hDens]
  change |∫ x, G x| ≤ _
  have he : (∫ x, G x) = (∫ x, H x)+(∫ x, (G-H) x) := by
    change (∫ x, G x) = (∫ x, H x)+(∫ x, G x-H x)
    rw [integral_sub hGi hHi]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  refine (abs_integral_le_integral_abs).trans ?_
  rw [←integral_const_mul]
  exact integral_mono_ae hdiff.abs (hI.const_mul _) (ae_of_all _ hpt)

end ChaosF.S6

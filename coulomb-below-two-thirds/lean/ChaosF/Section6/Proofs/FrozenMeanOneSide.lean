module
public import ChaosF.Section6.Proofs.FrozenMeanOffsetReplace
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- Take the coarse score outside the signed conditional integral
and charge the two replacement errors to the absolute fine mean. -/
theorem frozen_mean_one_side
    (p b : Pos → ℝ) (hp : Measurable p) (hb : Measurable b)
    (hpn : ∀ x, 0 ≤ p x) (hbn : ∀ x, 0 ≤ b x)
    (ε δ C C₀ A E₀ : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hE₀ : 0 ≤ E₀) (hclose : ∀ x, |p x-b x| ≤ ε*b x)
    (D S : Pos → Pos) (S₀ : Pos) (hD : Measurable D) (hS : Measurable S)
    (hSb : ∀ x, D x≠0 → ‖S x‖ ≤ C) (hSδ : ∀ x, D x≠0 → ‖S x-S₀‖ ≤ δ)
    (hS₀ : ‖S₀‖ ≤ C₀) (hI : Integrable (fun x => b x*‖D x‖))
    (habs : (∫ x, b x*‖D x‖) ≤ A) (hsign : ‖∫ x, b x • D x‖ ≤ E₀) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
    |∫ x, inner ℝ (D x) (S x) ∂μ| ≤ E₀*C₀+4*(ε*C+δ)*A := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
  have hpb (x : Pos) : p x ≤ 2*b x := by
    have h := le_abs_self (p x-b x)
    linarith [hclose x,mul_le_mul_of_nonneg_right hε₁ (hbn x),hbn x]
  have hIp : Integrable (fun x => p x*‖D x‖) := by
    apply (hI.const_mul 2).mono' (hp.mul hD.norm).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖p x * ‖D x‖‖ ≤ 2*(b x*‖D x‖)
    rw [Real.norm_of_nonneg (mul_nonneg (hpn x) (norm_nonneg _)),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpb x) (norm_nonneg _)
  have hIb : Integrable (fun x => b x • D x) := by
    apply hI.mono' (hb.smul hD).aestronglyMeasurable
    exact ae_of_all _ fun x => by change ‖b x • D x‖ ≤ _; rw [norm_smul,Real.norm_of_nonneg (hbn x)]
  have hMeas : |∫ x, inner ℝ (D x) (S x) ∂μ|  ≤ 
      |∫ x, b x*inner ℝ (D x) S₀|+2*(ε*C+δ)*(∫ x, ‖D x‖ ∂μ) :=
    frozen_mean_offset_replace p b hp hb hpn hbn ε δ C hε hε₁ hδ hC
      hclose D S S₀ hD hS hSb hSδ hIp
  have hInt : (∫ x, ‖D x‖ ∂μ) ≤ 2*A := by
    rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (μ:=volume)]
    have he : (∫ x, ((ENNReal.ofReal (p x)).toReal) • ‖D x‖) = ∫ x, p x*‖D x‖ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change ((ENNReal.ofReal (p x)).toReal) • ‖D x‖ = p x*‖D x‖
      rw [ENNReal.toReal_ofReal (hpn x),smul_eq_mul]
    rw [he]
    have hi : (∫ x, p x*‖D x‖) ≤ ∫ x, 2*(b x*‖D x‖) := by
      refine integral_mono_ae hIp (hI.const_mul 2) (ae_of_all _ fun x => ?_)
      change p x*‖D x‖ ≤ 2*(b x*‖D x‖)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpb x) (norm_nonneg _)
    rw [integral_const_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left habs (by norm_num))
  have hSigned : |∫ x, b x*inner ℝ (D x) S₀| ≤ E₀*C₀ := by
    have he : (∫ x, b x*inner ℝ (D x) S₀) = inner ℝ (∫ x, b x • D x) S₀ := by
      rw [real_inner_comm,←integral_inner hIb S₀]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change b x*inner ℝ (D x) S₀ = inner ℝ S₀ (b x • D x)
      rw [real_inner_smul_right,real_inner_comm (D x) S₀]
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hsign hS₀ (norm_nonneg _) hE₀)
  exact hMeas.trans ((add_le_add hSigned (mul_le_mul_of_nonneg_left hInt (by positivity))).trans_eq (by ring))

end ChaosF.S6

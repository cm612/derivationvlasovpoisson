module
public import ChaosF.Section6.Proofs.FrozenMeanActualCancel

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory

/-- Absolute tests need only the lower Jacobian bound. The estimate
is one-sided and uniform in the fixed right endpoint. -/
theorem frozen_mean_absolute_density :
    ∃ C : ℝ, 0<C ∧ ∀ (φ : Pos → Pos) (b : Pos → ℝ) (M : ℝ),
      0 ≤ M → φ 0=0 →
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x, 0 ≤ b x) → (∀ x∈ball (0:Pos) 3, b x ≤ M) →
      (∀ x, 1<‖x‖ → b x=0) →
      ∀ (a : Pos) (r : ℝ), 0<r →
      ∀ (G : Pos → ℝ), (∀ x, 0 ≤ G x) → Integrable G →
      (∫ x, b x*G (a-r • φ x)) ≤ C*M*r^(-(3:ℝ))*(∫ y, G y) := by
  obtain ⟨d,hd,hdet⟩ := frozen_det_lower_bound
  refine ⟨d⁻¹,inv_pos.mpr hd,?_⟩
  intro φ b M hM hφ0 hφ hφn hb hMb hb₀ a r hr G hG hGi
  let S := ball (0:Pos) 3
  let V := ball (0:Pos) 2
  let p := V.indicator (frozenPushDensity φ S b)
  have happ := frozen_map_approx_id φ S (convex_ball _ _) hφ hφn
  have hc : dist (φ 0) 0 ≤ 1/8 := by simp [hφ0]
  have hcov := frozen_map_covers_inner_ball φ 0 happ hc
  have hI : InjOn φ S := fun x hx y hy hxy => by
    have hh := frozen_map_anti_id φ S happ x hx y hy
    rwa [hxy,dist_self,mul_zero,dist_le_zero] at hh
  have hφd (x : Pos) (hx : x∈S) := hdet (fderiv ℝ φ x) ((hφn x hx).trans (by norm_num))
  have hp (x : Pos) : 0 ≤ p x ∧ p x ≤ d⁻¹*M := by
    by_cases hx : x∈V
    · obtain ⟨y,hy,rfl⟩ := hcov hx
      unfold p frozenPushDensity
      rw [indicator_of_mem hx]
      dsimp only
      rw [hI.leftInvOn_invFunOn hy]
      have hpos := abs_nonneg (fderiv ℝ φ y).det
      refine ⟨div_nonneg (hb y) hpos,?_⟩
      rw [mul_comm,←div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hM hd (hφd y hy) |>.trans' (div_le_div_of_nonneg_right (hMb y hy) hpos)
    · simp [p,indicator_of_notMem hx]; positivity
  obtain ⟨v,hv⟩ := exists_norm_eq Pos (c:=1) (by norm_num)
  let F := fun x => G (a-r • x) • v
  have heq := frozen_local_push_density φ 0 happ hc hφ
    (fun x hx => abs_ne_zero.mp (lt_of_lt_of_le hd (hφd x hx)).ne') b hb₀ F
  have heq' : (∫ x, b x*G (a-r • φ x)) • v = ∫ y, p y • F y := by
    rw [←integral_smul_const]
    rw [←integral_indicator measurableSet_ball] at heq
    convert heq using 1
    · apply integral_congr_ae
      exact ae_of_all _ fun x => (smul_smul _ _ _).symm
    · apply integral_congr_ae
      exact ae_of_all _ fun x => by by_cases hx : x∈V <;> simp [p,hx,V,S]
  have hs := frozen_density_rescale a (-r) (neg_ne_zero.mpr hr.ne') p (fun y => G y • v)
  simp only [neg_smul,←sub_eq_add_neg] at hs
  change (∫ x, p x • F x) = _ at hs
  rw [hs] at heq'
  have hcoef : |(((-r)^3)⁻¹ : ℝ)| = r^(-(3:ℝ)) := by
    rw [abs_inv,abs_pow,abs_neg,abs_of_pos hr,Real.rpow_neg hr.le]
    norm_num
  rw [hcoef] at heq'
  have hn := congrArg norm heq'
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun x => mul_nonneg (hb x) (hG _)))] at hn
  rw [hn]
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (hGi.const_mul (d⁻¹*M*r^(-(3:ℝ))))
  refine ae_of_all _ fun x => ?_
  rw [norm_smul,norm_smul,hv,mul_one,Real.norm_of_nonneg (hG x),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (hp _).1)]
  calc
    _ ≤ (r^(-(3:ℝ))*(d⁻¹*M))*G x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp _).2 (Real.rpow_nonneg hr.le _)) (hG x)
    _ = _ := by ring

end ChaosF.S6

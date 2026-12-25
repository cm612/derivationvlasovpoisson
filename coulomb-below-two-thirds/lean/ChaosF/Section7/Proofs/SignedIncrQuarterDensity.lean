module
public import ChaosF.Section6.Proofs.FrozenMeanActualCancel
public import ChaosF.Section7.Proofs.SignedIncrQuarterCover
public import ChaosF.Section7.Proofs.SignedIncrQuarterPush

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6
open CoulombCutoff (Pos)
open scoped NNReal

/-- Absolute tests need only the lower Jacobian bound. The estimate
is one-sided and uniform in the fixed right endpoint. -/
theorem signed_incr_quarter_absolute_density :
    ∃ C : ℝ, 0<C ∧ ∀ (φ : Pos → Pos) (b : Pos → ℝ) (M : ℝ),
      0 ≤ M → dist (φ 0) 0 ≤ 1/8 →
      ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0) →
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) →
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/4) →
      (∀ x, 0 ≤ b x) → (∀ x∈ball (0:Pos) 3, b x ≤ M) →
      (∀ x, 1<‖x‖ → b x=0) →
      ∀ (a : Pos) (r : ℝ), 0<r →
      ∀ (G : Pos → ℝ), (∀ x, 0 ≤ G x) → Integrable G →
      (∫ x, b x*G (a-r • φ x)) ≤ C*M*r^(-(3:ℝ))*(∫ y, G y) := by
  obtain ⟨d,hd,hdet⟩ := frozen_det_lower_bound
  refine ⟨d⁻¹,inv_pos.mpr hd,?_⟩
  intro φ b M hM hc happ hφ hφn hb hMb hb₀ a r hr G hG hGi
  let S := ball (0:Pos) 3
  let V := ball (0:Pos) 2
  let p := V.indicator (frozenPushDensity φ S b)
  have hcov := signed_incr_map_covers_inner_ball φ 0 happ hc
  let e : Pos ≃L[ℝ] Pos := ContinuousLinearEquiv.refl ℝ Pos
  have hne : (1/4:ℝ≥0) < ‖(e.symm : Pos →L[ℝ] Pos)‖₊⁻¹ := by
    norm_num [e,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnNorm_id]
  have hI : InjOn φ S := (happ.toOpenPartialHomeomorph φ S (f' := e)
    (Or.inr hne) isOpen_ball).injOn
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
  have heq := signed_incr_quarter_push_amplitude φ 0 happ hc hφ
    (fun x hx => abs_ne_zero.mp (lt_of_lt_of_le hd (hφd x hx)).ne') b hb₀
    (fun _ y => G (a-r • y))
  have heq' : (∫ x, b x*G (a-r • φ x)) • v = ∫ y, p y • F y := by
    rw [heq,←integral_smul_const,←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    by_cases hy : y∈V <;> simp [V,S,p,F,hy,smul_smul]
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

end ChaosF.S7

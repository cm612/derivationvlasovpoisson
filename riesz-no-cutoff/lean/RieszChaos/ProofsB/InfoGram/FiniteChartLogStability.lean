module

public import RieszChaos.ProofsB.VariantSub.ChartStability
public import RieszChaos.ProofsB.VariantSub.RelativeLogBounds

/-! # Uniform comparison of two positive finite-regularity initial laws -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped ContDiff NNReal

set_option maxHeartbeats 950000 in
theorem fixed_finite_chart_log_stability {K : ℝ} (hStab : VariantChartStabilityBudget K) :
    ∃ C₁≥0,∀ {T R B e : ℝ} {χ : ℝ → ℝ} {g h : Phase → ℝ},
    0≤T → 0≤R → 0≤B → 0≤e → VariantTailCutoff χ →
    ContDiff ℝ 1 g → Continuous h →
    (∀ z,0<g z) → (∀ z,0<h z) →
    (∀ z,‖g z‖≤B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖≤B*w1PhaseWeight z ∧
      ‖fderiv ℝ (fun z=>Real.log (g z)) z‖≤B) →
    (∀ z,‖h z‖≤B*w1PhaseWeight z) →
    (∀ z,|Real.log (g z)-Real.log (h z)|≤e) →
    ∀ (P : VariantPhysicalProfile T R 2 0 χ g) (Q : VariantPhysicalProfile T R 2 0 χ h),
      let M := Real.exp (max 1 R*T)*T
      M*K*(2*B+B*3^10)*(21:ℝ)^10≤1/2 →
      ∀ t z,|Real.log (P.density t z)-Real.log (Q.density t z)|≤
        e+B*(2*M*(C₁*(B*(21:ℝ)^10)*(Real.exp e-1))) := by
  obtain ⟨C,hC,H⟩ := variant_weighted_field_stability
  refine ⟨C,hC,?_⟩
  intro T R B e χ g h hT hR hB he hχ hg hh hp hq hgB hhB hLog P Q M hSmall t z
  let W := (21:ℝ)^10
  let e' := C*(B*W)*(Real.exp e-1)
  have hW : 0≤W := by dsimp [W]; positivity
  have hExp : 0≤Real.exp e-1 := sub_nonneg.mpr (by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr he)
  have he' : 0≤e' := mul_nonneg (mul_nonneg hC (mul_nonneg hB hW)) hExp
  have hLipG (x y : Phase) : |Real.log (g x)-Real.log (g y)|≤B*‖x-y‖ := by
    have H := lipschitzWith_of_nnNorm_fderiv_le
      (f:=fun z=>Real.log (g z)) (C:=⟨B,hB⟩)
      ((hg.differentiable one_ne_zero).log (fun z=>(hp z).ne'))
      (by intro z; change ((‖fderiv ℝ (fun z=>Real.log (g z)) z‖₊ : NNReal):ℝ) ≤ B
          rw [coe_nnNorm]; exact (hgB z).2.2)
    have hh := H.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs] at hh
    exact hh
  have hΨ (s : ℝ) : Continuous (Q.picard.inverse 0 s) := by
    rw [show Q.picard.inverse 0 s=Q.characteristic 0 (clampLE T s) from funext (Q.inverse_eq s)]
    exact (Q.flow.continuous_joint (lipschitzWith_vlasovField Q.force_lip)).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hErr s x : ‖variantRieszField 2 0 χ (fun s z=>g (Q.picard.inverse 0 s z)) s x-
      variantRieszField 2 0 χ Q.density s x‖≤e' := by
    let f₁ (z : Phase) := g (Q.picard.inverse 0 s z)
    let f₂ (z : Phase) := h (Q.picard.inverse 0 s z)
    have b₁ z : ‖f₁ z‖≤(B*W)*(japaneseBracket z^10)⁻¹ :=
      ((hgB _).1.trans (mul_le_mul_of_nonneg_left (Q.weight_bound s z) hB)).trans_eq (by unfold w1PhaseWeight; ring)
    have b₂ z : ‖f₂ z‖≤(B*W)*(japaneseBracket z^10)⁻¹ :=
      ((hhB _).trans (mul_le_mul_of_nonneg_left (Q.weight_bound s z) hB)).trans_eq (by unfold w1PhaseWeight; ring)
    have b₃ z : ‖f₁ z-f₂ z‖ ≤ ((Real.exp e-1)*(B*W))*(japaneseBracket z^10)⁻¹ := by
      have hy : 0<f₂ z := hq _
      have H := variant_log_to_relative (hp (Q.picard.inverse 0 s z)) hy he (hLog (Q.picard.inverse 0 s z))
      have b' := b₂ z
      rw [Real.norm_of_nonneg hy.le] at b'
      exact H.trans ((mul_le_mul_of_nonneg_left b' hExp).trans_eq (by ring))
    have Hb := H hχ (by norm_num : (1:ℝ)<2) le_rfl le_rfl f₁ f₂
      (hg.continuous.comp (hΨ s)) (hh.comp (hΨ s))
      (mul_nonneg hB hW) (mul_nonneg hB hW) (mul_nonneg hExp (mul_nonneg hB hW)) b₁ b₂ b₃ x
    exact Hb.trans_eq (by dsimp [e']; ring)
  have hGap := hStab hT hR hB he' hχ (by norm_num : (1:ℝ)<2) le_rfl le_rfl
    (hg.differentiable one_ne_zero) (fun z=>(hgB z).1) (fun z=>(hgB z).2.1) P Q hSmall hErr t z
  let x := P.picard.inverse 0 t z
  let y := Q.picard.inverse 0 t z
  exact ((abs_sub_le (Real.log (g x)) (Real.log (g y)) (Real.log (h y))).trans
    (add_le_add ((hLipG x y).trans (mul_le_mul_of_nonneg_left hGap hB)) (hLog y))).trans_eq
    (by dsimp [e',W]; ring)

end RieszChaos.ProofsB

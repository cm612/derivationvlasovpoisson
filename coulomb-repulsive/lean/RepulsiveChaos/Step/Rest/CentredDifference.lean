module
public import RepulsiveChaos.Step.Rest.NearProjection

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Near cutoff kernel retains boundedness, continuity and oddness. -/
theorem near_radial_facts (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ R : ℝ)
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) :
    let K := radialForce χ (coreForce ε σ) R
    Continuous K ∧ (∀ x,K (-x) = -K x) ∧ ∀ x,‖K x‖ ≤ ε^(-2:ℝ) := by
  dsimp
  have hCore := coreForce_bound_proof hε hσ hσ'
  refine ⟨(hχ.smooth.continuous.comp (continuous_norm.div_const R)).smul hCore.1,?_,?_⟩
  · intro x
    unfold radialForce
    rw [norm_neg,coreForce_odd_proof,smul_neg]
  · intro x
    unfold radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_mul_of_nonneg_right (hχ.range _).2 (norm_nonneg _)).trans (by simpa using hCore.2 x)

/-- Pointwise centred-score difference. The score bounds of RepulsiveData
are global in phase space, so no velocity cap is needed in this estimate. -/
theorem centred_near_difference_bound (T pad C c : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ t ∈ paddedWindow T pad,∀ ε σ R : ℝ, 0 < ε → 0 < σ → σ < 1 → 0 < R →
    ∀ z z' w w' : Phase,
      let K := radialForce χ (coreForce ε σ) R
      |centredScore f K t z z'-centredScore f K t w w'| ≤
        2*C*‖K (z.1-z'.1)-K (w.1-w'.1)‖+
        C*(‖z-w‖+‖z'-w'‖)*‖K (w.1-w'.1)‖+
        M*R*(‖z-w‖+‖z'-w'‖) := by
  obtain ⟨M,hM,hmean⟩ := near_projection_bounds T pad C c χ hχ
  refine ⟨2*max C 0*M,by positivity,?_⟩
  intro f hf t ht ε σ R hε hσ hσ' hR z z' w w'
  let K := radialForce χ (coreForce ε σ) R
  have hK := near_radial_facts χ hχ ε σ R hε hσ hσ'
  change Continuous K ∧ (∀ x,K (-x) = -K x) ∧ ∀ x,‖K x‖ ≤ ε^(-2:ℝ) at hK
  obtain ⟨hc,hodd,hb⟩ := hK
  obtain ⟨hmean₀,hmean₁⟩ := hmean f hf t ht ε σ R hε hσ hσ' hR
  let P (z : Phase) := inner ℝ (score f t z) (forceMean K f t z.1)
  let Q (z z' : Phase) := pairScore f K t z z'
  have hp (z w : Phase) : |P z-P w| ≤ 2*C*M*R*‖z-w‖ := by
    unfold P
    rw [show inner ℝ (score f t z) (forceMean K f t z.1)-inner ℝ (score f t w) (forceMean K f t w.1) =
      inner ℝ (score f t z-score f t w) (forceMean K f t z.1)+
        inner ℝ (score f t w) (forceMean K f t z.1-forceMean K f t w.1) by rw [inner_sub_left,inner_sub_right]; ring]
    have hh₁ := (norm_inner_le_norm (𝕜:=ℝ) (score f t z-score f t w) (forceMean K f t z.1)).trans
      (mul_le_mul (shell_score_lip hf ht z w) (hmean₀ z.1) (norm_nonneg _) (mul_nonneg hf.C_pos.le (norm_nonneg _)))
    have hh₂ := (norm_inner_le_norm (𝕜:=ℝ) (score f t w) (forceMean K f t z.1-forceMean K f t w.1)).trans
      (mul_le_mul (shell_score_norm_le hf ht w) (hmean₁ z.1 w.1) (norm_nonneg _) hf.C_pos.le)
    rw [Real.norm_eq_abs] at hh₁ hh₂
    have hpos := norm_fst_le (z-w)
    have h₂' : C*(M*R*‖z.1-w.1‖) ≤ C*(M*R*‖z-w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos (by positivity)) hf.C_pos.le
    exact (abs_add_le _ _).trans (by linarith)
  have hQ : |Q z z'-Q w w'| ≤
      2*C*‖K (z.1-z'.1)-K (w.1-w'.1)‖+
      C*(‖z-w‖+‖z'-w'‖)*‖K (w.1-w'.1)‖ := by
    unfold Q pairScore
    rw [show inner ℝ (score f t z-score f t z') (K (z.1-z'.1))-
      inner ℝ (score f t w-score f t w') (K (w.1-w'.1)) =
      inner ℝ (score f t z-score f t z') (K (z.1-z'.1)-K (w.1-w'.1))+
      inner ℝ ((score f t z-score f t w)-(score f t z'-score f t w')) (K (w.1-w'.1)) by
        simp only [inner_sub_left,inner_sub_right]; ring]
    have hs₁ : ‖score f t z-score f t z'‖ ≤ 2*C := (norm_sub_le _ _).trans (by linarith [shell_score_norm_le hf ht z,shell_score_norm_le hf ht z'])
    have hs₂ : ‖(score f t z-score f t w)-(score f t z'-score f t w')‖ ≤ C*(‖z-w‖+‖z'-w'‖) :=
      (norm_sub_le _ _).trans ((add_le_add (shell_score_lip hf ht z w) (shell_score_lip hf ht z' w')).trans_eq (by ring))
    have hh₁ := (norm_inner_le_norm (𝕜:=ℝ) (score f t z-score f t z') (K (z.1-z'.1)-K (w.1-w'.1))).trans
      (mul_le_mul_of_nonneg_right hs₁ (norm_nonneg _))
    have hh₂ := (norm_inner_le_norm (𝕜:=ℝ) ((score f t z-score f t w)-(score f t z'-score f t w')) (K (w.1-w'.1))).trans
      (mul_le_mul_of_nonneg_right hs₂ (norm_nonneg _))
    rw [Real.norm_eq_abs] at hh₁ hh₂
    exact (abs_add_le _ _).trans (add_le_add hh₁ hh₂)
  change |centredScore f K t z z'-centredScore f K t w w'| ≤ _
  rw [centred_eq hf ht K hc.measurable hodd _ hb,centred_eq hf ht K hc.measurable hodd _ hb]
  change |Q z z'-P z-P z'-(Q w w'-P w-P w')| ≤ _
  rw [show Q z z'-P z-P z'-(Q w w'-P w-P w') =
    (Q z z'-Q w w')-(P z-P w)-(P z'-P w') by ring]
  calc
    _ ≤ |Q z z'-Q w w'|+|P z-P w|+|P z'-P w'| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by rw [max_eq_left hf.C_pos.le]; linarith [hQ,hp z w,hp z' w']

end RepulsiveChaos.StepRest

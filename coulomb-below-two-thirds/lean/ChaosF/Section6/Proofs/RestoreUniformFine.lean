module
public import ChaosF.Section6.Proofs.RestoreUnitVariation
public import ChaosF.Section6.Proofs.RestoreScaleVolume

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open scoped ENNReal

private theorem restore_profile_scaling (ζ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    coreForce ζ ε x = ε^(-(2:ℝ)) • coreForce ζ 1 (ε⁻¹ • x) := by
  by_cases hx : x = 0
  · subst x
    simp [coreForce]
  have hx' : ε⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have hn : ‖ε⁻¹ • x‖=‖x‖/ε := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [coreForce,coreForce,if_neg hx,if_neg hx',hn,div_one,Real.one_rpow,one_mul]
  simp only [smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  field_simp [hε.ne',hnx] <;> ring

private theorem restore_unit_core_difference (ζ ζ₀ : ℝ → ℝ) (x : Pos) :
    coreForce ζ 1 x-coreForce ζ₀ 1 x =
      (ζ ‖x‖-ζ₀ ‖x‖) • restoreAnnularField x := by
  by_cases hx : x = 0
  · subst x
    simp [coreForce,restoreAnnularField]
  have hn := norm_pos_iff.mpr hx
  unfold coreForce coreProfile restoreAnnularField
  simp only [if_neg hx,Real.one_rpow,one_mul,div_one,smul_sub,smul_smul,add_mul,mul_assoc]
  simp_rw [show ‖x‖^(1-sigmaStar)*‖x‖⁻¹ = ‖x‖^(-sigmaStar) by
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]; congr 1; ring]
  simp_rw [show ‖x‖^(-(2:ℝ))*‖x‖⁻¹ = ‖x‖^(-(3:ℝ)) by
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]; norm_num]
  module

theorem restore_uniform_core_correction :
    ∃ C : ℝ, 0 < C ∧ ∀ (ζ ζ₀ : ℝ → ℝ), Cutoff ζ → Cutoff ζ₀ →
      ∀ ε > 0, ∀ d ≥ 0, ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x-y‖ ≤ d →
          ‖(coreForce ζ ε x-coreForce ζ₀ ε x)-(coreForce ζ ε y-coreForce ζ₀ ε y)‖ ≤ G x+G y) ∧
        (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (C*d) := by
  obtain ⟨C,hC,hunit⟩ := restore_unit_variation
  refine ⟨C,hC,?_⟩
  intro ζ ζ₀ hζ hζ₀ ε hε d hd
  let f (r : ℝ) := ζ (max 0 r)
  let f₀ (r : ℝ) := ζ₀ (max 0 r)
  have hf : Continuous f := hζ.smooth.continuousOn.comp_continuous
    (continuous_const.max continuous_id) (fun r => le_max_left _ _)
  have hf₀ : Continuous f₀ := hζ₀.smooth.continuousOn.comp_continuous
    (continuous_const.max continuous_id) (fun r => le_max_left _ _)
  have hm : Antitone f := fun a b hab => hζ.antitone (le_max_left _ _) (le_max_left _ _)
    (max_le_max le_rfl hab)
  have hm₀ : Antitone f₀ := fun a b hab => hζ₀.antitone (le_max_left _ _) (le_max_left _ _)
    (max_le_max le_rfl hab)
  have hsame (r : ℝ) (hr : r < 3/4 ∨ 1 < r) : f r = f₀ r := by
    rcases hr with hr|hr
    · have hh : max 0 r ≤ 3/4 := max_le (by norm_num) hr.le
      exact (hζ.one_of_le _ (le_max_left _ _) hh).trans (hζ₀.one_of_le _ (le_max_left _ _) hh).symm
    · have hh : 1 ≤ max 0 r := hr.le.trans (le_max_right _ _)
      exact (hζ.zero_of_ge _ hh).trans (hζ₀.zero_of_ge _ hh).symm
  obtain ⟨W,hW,hW₀,hWp,hWi⟩ := hunit f f₀ hf hf₀ hm hm₀
    (fun r => hζ.mem_Icc _ (le_max_left _ _)) (fun r => hζ₀.mem_Icc _ (le_max_left _ _))
    hsame (d/ε) (div_nonneg hd hε.le)
  let G (x : Pos) := ε^(-(2:ℝ))*W (ε⁻¹ • x)
  have hε2 : 0 ≤ ε^(-(2:ℝ)) := Real.rpow_nonneg hε.le _
  have hMeas : Measurable (fun x : Pos => ε⁻¹ • x) := (continuous_id.const_smul ε⁻¹).measurable
  refine ⟨G,measurable_const.mul (hW.comp hMeas),fun x => mul_nonneg hε2 (hW₀ _),?_,
    restore_scale_translation_mass ε d C hε hd hC.le W hW hWi⟩
  intro x y hxy
  have hdist : ‖ε⁻¹ • x-ε⁻¹ • y‖ ≤ d/ε := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hε.le)
  have hh := hWp (ε⁻¹ • x) (ε⁻¹ • y) hdist
  have hEq (z : Pos) : coreForce ζ 1 z-coreForce ζ₀ 1 z =
      (f ‖z‖-f₀ ‖z‖) • restoreAnnularField z := by
    simpa [f,f₀,max_eq_right (norm_nonneg z)] using restore_unit_core_difference ζ ζ₀ z
  simp_rw [restore_profile_scaling _ hε,←smul_sub,hEq]
  rw [norm_smul,Real.norm_of_nonneg hε2]
  exact (mul_le_mul_of_nonneg_left hh hε2).trans_eq (mul_add _ _ _)

end ChaosF.S6

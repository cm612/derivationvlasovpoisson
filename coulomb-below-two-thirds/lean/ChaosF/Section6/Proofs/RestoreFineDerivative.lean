module
public import ChaosF.Section6.Proofs.RestoreCoreDerivative
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

theorem restore_core_fderiv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε > 0, ∀ x : Pos, x ≠ 0 →
      ‖fderiv ℝ (coreForce ζ ε) x‖ ≤ C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) := by
  obtain ⟨C,hC,hunit⟩ := restore_core_unit_fderiv hζ
  refine ⟨C,hC,?_⟩
  intro ε hε x hx
  let S : Pos →L[ℝ] Pos := ε⁻¹ • ContinuousLinearMap.id ℝ Pos
  let y := S x
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have hr := norm_pos_iff.mpr hx
  have hyN : ‖y‖=‖x‖/ε := by
    change ‖ε⁻¹ • x‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
  have hS : ‖S‖ ≤ ε⁻¹ := by
    unfold S
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hd := ((restore_core_contDiffAt hζ one_pos hy).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (coreForce ζ ε)
      (ε^(-(2:ℝ)) • ((fderiv ℝ (coreForce ζ 1) y).comp S)) x := by
    have hh := (hd.comp x S.hasFDerivAt).const_smul (ε^(-(2:ℝ)))
    convert hh using 1
    funext u
    exact restore_core_scaling ζ hε u
  have hmax : max 1 ‖y‖ = max ε ‖x‖/ε := by
    rw [hyN,← max_div_div_right hε.le,div_self hε.ne']
  have hi : (‖y‖)⁻¹=ε/‖x‖ := by rw [hyN,inv_div]
  rw [hd'.fderiv,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
  calc
    _ ≤ ε^(-(2:ℝ)) * (‖fderiv ℝ (coreForce ζ 1) y‖ * ‖S‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
    _ ≤ ε^(-(2:ℝ)) * ((C*((max 1 ‖y‖)^3)⁻¹*(1+‖y‖⁻¹))*ε⁻¹) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hunit y hy) hS (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      rw [hmax,hi,Real.rpow_neg hε.le,Real.rpow_two]
      have hmax₀ : 0 < max ε ‖x‖ := hε.trans_le (le_max_left _ _)
      field_simp [hε.ne',hr.ne',hmax₀.ne'] <;> ring

/-- Bounds suitable for translating the fine force on a segment away
from the origin; the extra inverse first power is integrable in 3D. -/
theorem restore_fine_fderiv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε ρ : ℝ), 0 < ε → ε ≤ ρ →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (coreForce ζ ε) ρ Kt →
      ∀ x : Pos, x ≠ 0 →
        DifferentiableAt ℝ (fun y => coreForce ζ ε y-Kt y) x ∧
        ‖fderiv ℝ (fun y => coreForce ζ ε y-Kt y) x‖ ≤
          C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) := by
  obtain ⟨C,hC,hcore⟩ := restore_core_fderiv hζ
  refine ⟨C+max 0 (Bs 1),by positivity,?_⟩
  intro ε ρ hε heρ Kt hKt x hx
  have h1 := (restore_core_contDiffAt hζ hε hx).differentiableAt (by simp)
  have h2 := hKt.smooth.differentiable (by simp) x
  refine ⟨h1.sub h2,?_⟩
  change ‖fderiv ℝ (coreForce ζ ε - Kt) x‖ ≤ _
  rw [fderiv_sub h1 h2]
  have hρ := hε.trans_le heρ
  have hb := hKt.bounds 1 x
  simp only [norm_iteratedFDeriv_one,Nat.cast_one] at hb
  norm_num at hb
  have hh : ‖fderiv ℝ Kt x‖ ≤ max 0 (Bs 1)*((max ε ‖x‖)^3)⁻¹ := by
    refine hb.trans ((mul_le_mul_of_nonneg_right (le_max_right 0 (Bs 1)) (by positivity)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    apply inv_anti₀ (pow_pos (hε.trans_le (le_max_left _ _)) 3)
    exact pow_le_pow_left₀ (by positivity) (max_le (by linarith [norm_nonneg x]) (by linarith)) 3
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) +
        max 0 (Bs 1)*((max ε ‖x‖)^3)⁻¹ := add_le_add (hcore ε hε x hx) hh
    _ ≤ C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) +
        max 0 (Bs 1)*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (by simp [div_nonneg hε.le (norm_nonneg x)]))
    _ = _ := by ring

end ChaosF.S6

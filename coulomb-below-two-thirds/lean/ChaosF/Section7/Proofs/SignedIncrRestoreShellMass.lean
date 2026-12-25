module

public import ChaosF.Section6.Proofs.RestoreSubcriticalVolume
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 CoulombCutoff
open scoped ENNReal

private theorem restore_shell_scale (S z p : ℝ) (hS : 0 ≤ S) (hz : 0 < z) :
    z^(-3:ℝ)*(z^p*(S*z)^(3-p))=S^(3-p) := by
  rw [Real.mul_rpow hS hz.le]
  calc
    _ = S^(3-p)*(z^(-3:ℝ)*(z^p*z^(3-p))) := by ring
    _ = _ := by
      rw [←Real.rpow_add hz,←Real.rpow_add hz,show -3+(p+(3-p))=0 by ring,Real.rpow_zero,mul_one]

/-- The normalized shell majorant has bounded mass in dimension three,
uniformly in the radius of the shell. -/
theorem signed_incr_restore_shell_mass (A z p : ℝ) (hA : 0 ≤ A)
    (hz : 0 < z) (hp : p < 3) :
    (∫⁻ x : Pos, ENNReal.ofReal ((closedBall (0:Pos) ((A+1)*z)).indicator
      (fun y => z^(-3:ℝ)*(1+(z/‖y‖)^p)) x)) ≤
      ENNReal.ofReal (4*Real.pi*((A+2)^(3:ℝ)/3+(A+2)^(3-p)/(3-p))) := by
  let R := (A+1)*z
  let S := (A+2)*z
  let U := closedBall (0:Pos) R
  let f := U.indicator (fun _ : Pos => z^(-3:ℝ))
  let g := U.indicator (fun x : Pos => (z^(-3:ℝ)*z^p)*‖x‖^(-p))
  have hS₀ : 0 < S := by unfold S; positivity
  have hRS : R < S := by unfold R S; nlinarith only [hz]
  have hf₀ : ∀ x, 0 ≤ f x := fun _ => indicator_nonneg (fun _ _ => by positivity) _
  have hg₀ : ∀ x, 0 ≤ g x := fun _ => indicator_nonneg (fun _ _ => by positivity) _
  have hf : Measurable f := measurable_const.indicator measurableSet_closedBall
  have hEq (x : Pos) : U.indicator (fun y : Pos => z^(-3:ℝ)*(1+(z/‖y‖)^p)) x=f x+g x := by
    by_cases hx : x ∈ U
    · simp only [f,g,indicator_of_mem hx]
      rw [Real.div_rpow hz.le (norm_nonneg x),Real.rpow_neg (norm_nonneg x)]
      ring
    · simp [f,g,indicator_of_notMem hx]
  have h₁ : (∫⁻ x, ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal (z^(-3:ℝ)*(4*Real.pi*S^(3:ℝ)/3)) := by
    simpa [f,U] using restore_subcritical_ball R S 0 (z^(-3:ℝ)) hS₀ hRS (by norm_num) (by positivity)
  have h₂ := restore_subcritical_ball R S p (z^(-3:ℝ)*z^p) hS₀ hRS hp (by positivity)
  calc
    _ = (∫⁻ x, ENNReal.ofReal (f x))+(∫⁻ x, ENNReal.ofReal (g x)) := by
      have he (x : Pos) : ENNReal.ofReal (f x+g x) = ENNReal.ofReal (f x)+ENNReal.ofReal (g x) :=
        ENNReal.ofReal_add (hf₀ x) (hg₀ x)
      simp_rw [show closedBall (0:Pos) ((A+1)*z)=U by rfl,hEq,he]
      exact lintegral_add_left hf.ennreal_ofReal (fun x => ENNReal.ofReal (g x))
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hK := restore_shell_scale (A+2) z p (by positivity) hz
      have hK₀ := restore_shell_scale (A+2) z 0 (by positivity) hz
      simp only [Real.rpow_zero,mul_one,sub_zero] at hK₀
      change z^(-3:ℝ)*(4*Real.pi*S^(3:ℝ)/3)+(z^(-3:ℝ)*z^p)*(4*Real.pi*S^(3-p)/(3-p)) = _
      unfold S
      linear_combination (4*Real.pi/3)*hK₀+(4*Real.pi/(3-p))*hK)

end ChaosF.S7

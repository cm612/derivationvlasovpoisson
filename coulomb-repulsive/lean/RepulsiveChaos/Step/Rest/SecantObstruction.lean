module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical

/-- The uncorrected RP5 small-core Lipschitz claim is false, even for y=0:
the ratio of force difference to ε^{-3} times distance diverges. -/
theorem core_secant_uniform_linear_false (ε σ C : ℝ) (hε : 0 < ε) (hσ : 0 < σ) :
    ∃ x : Pos, ‖x‖ ≤ ε/2 ∧
      C*ε^(-3:ℝ)*‖x‖ < ‖coreForce ε σ x-coreForce ε σ 0‖ := by
  let r := min (1/4:ℝ) ((|C|+1)^(-σ⁻¹))
  have hC : 0 < |C|+1 := by positivity
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1/4 := min_le_left _ _
  have hrp : r ≤ (|C|+1)^(-σ⁻¹) := min_le_right _ _
  have hs : ((|C|+1)^(-σ⁻¹))^(-σ:ℝ) = |C|+1 := by
    rw [← Real.rpow_mul hC.le,show -σ⁻¹ * -σ = 1 by field_simp [hσ.ne'],Real.rpow_one]
  have hp : C < r^(-σ) := by
    have hh := Real.rpow_le_rpow_of_nonpos hr hrp (neg_nonpos.mpr hσ.le)
    rw [hs] at hh
    linarith [le_abs_self C]
  let u : Pos := EuclideanSpace.single (0:Fin 3) (1:ℝ)
  have hu : ‖u‖=1 := by simp [u]
  let x := (ε*r) • u
  have hxnorm : ‖x‖=ε*r := by unfold x; rw [norm_smul,Real.norm_of_nonneg (by positivity),hu,mul_one]
  have hxpos : 0 < ‖x‖ := hxnorm.symm ▸ mul_pos hε hr
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  refine ⟨x,?_,?_⟩
  · rw [hxnorm]
    linarith [mul_le_mul_of_nonneg_left hr1 hε.le]
  · have hxε : ‖x‖ < ε := by rw [hxnorm]; nlinarith [mul_le_mul_of_nonneg_left hr1 hε.le]
    have hf : coreForce ε σ x=(ε^(-3:ℝ)*(‖x‖/ε)^(-σ)) • x := by
      rw [coreForce,if_neg hxne,if_neg (not_le_of_gt hxε)]
    have hnormforce : ‖coreForce ε σ x‖ = ε^(-3:ℝ)*(‖x‖/ε)^(-σ)*‖x‖ := by
      rw [hf]
      calc
        _ = ‖ε^(-3:ℝ)*(‖x‖/ε)^(-σ)‖*‖x‖ := norm_smul _ _
        _ = _ := by rw [Real.norm_of_nonneg (by positivity)]
    rw [show coreForce ε σ 0=0 by simp [coreForce],sub_zero,hnormforce,hxnorm]
    rw [mul_div_cancel_left₀ _ hε.ne']
    have hn : 0 < ε^(-3:ℝ)*(ε*r) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hp hn]


/-- This is the actual right-hand side of the uncorrected RP5 at y=0,
with its reference radius clamped by the core radius. -/
theorem RP5_core_claim_false (N : ℕ) (hN : 2 ≤ N) (δ σ C : ℝ) (hσ : 0 < σ) :
    ∃ x y : Pos, ‖x-y‖ ≤ max (coreRadius δ N) ‖y‖/2 ∧
      C*charge N*(‖x-y‖/(max (coreRadius δ N) ‖y‖)^3+
        (if ‖y‖ ≤ 2*coreRadius δ N then ((coreRadius δ N)^(-2:ℝ)*(‖x-y‖/coreRadius δ N)*
          (coreRadius δ N/max (coreRadius δ N) ‖y‖)^σ) else 0)) <
      charge N*‖coreForce (coreRadius δ N) σ x-coreForce (coreRadius δ N) σ y‖ := by
  let ε := coreRadius δ N
  have hNp : (0:ℝ)<N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
  have hε : 0 < ε := by unfold ε coreRadius; positivity
  have hq : 0 < charge N := by unfold charge; positivity
  obtain ⟨x,hx,h⟩ := core_secant_uniform_linear_false ε σ (2*C) hε hσ
  refine ⟨x,0,?_,?_⟩
  · change ‖x-0‖ ≤ max ε ‖(0:Pos)‖/2
    simpa [max_eq_left hε.le] using hx
  · change C*charge N*(‖x-0‖/(max ε ‖(0:Pos)‖)^3+
        (if ‖(0:Pos)‖ ≤ 2*ε then ε^(-2:ℝ)*(‖x-0‖/ε)*(ε/max ε ‖(0:Pos)‖)^σ else 0)) <
      charge N*‖coreForce ε σ x-coreForce ε σ 0‖
    rw [sub_zero,norm_zero,max_eq_left hε.le,if_pos (by positivity),div_self hε.ne',Real.one_rpow,mul_one,
      Real.rpow_neg hε.le,Real.rpow_ofNat]
    have he : C*charge N*(‖x‖/ε^3+(ε^2)⁻¹*(‖x‖/ε)) = charge N*((2*C)*ε^(-3:ℝ)*‖x‖) := by
      rw [Real.rpow_neg hε.le,Real.rpow_ofNat]
      field_simp [hε.ne']
      ring
    rw [he]
    exact mul_lt_mul_of_pos_left h hq

end RepulsiveChaos.StepRest

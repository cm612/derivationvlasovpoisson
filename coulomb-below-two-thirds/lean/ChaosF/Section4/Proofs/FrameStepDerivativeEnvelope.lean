module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Metric
open scoped Topology

/-- Convert a one-sided secant envelope into the derivative envelope
with no further regularity or profile constants. -/
theorem frame_step_deriv_envelope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : V→V) (A ε σ : ℝ) (hA : 0<A) (hε : 0<ε) (hσ : 0≤σ)
    (hsec : ∀ x y : V,y≠0→∀ Δ : ℝ,0≤Δ→Δ≤1/2→‖x-y‖≤Δ*max ε ‖y‖→
      ‖K x-K y‖≤A*Δ*(if ‖y‖≤2*ε then ε⁻¹^2*Real.sqrt (ε/‖y‖) else (‖y‖^2)⁻¹))
    (x : V) (hx : x≠0) :
    ‖fderiv ℝ K x‖≤4*A*(if ‖x‖≤ε then ε^(-3:ℝ)*(ε/‖x‖)^(1+σ) else ‖x‖^(-3:ℝ)) := by
  let r := ‖x‖
  let ρ := max ε r
  let w := if r≤2*ε then ε⁻¹^2*Real.sqrt (ε/r) else (r^2)⁻¹
  have hr : 0<r := norm_pos_iff.mpr hx
  have hρ : 0<ρ := hε.trans_le (le_max_left _ _)
  have hw : 0≤w := by unfold w; split <;> positivity
  have hderiv : ‖fderiv ℝ K x‖≤A*w/ρ := by
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards [Metric.ball_mem_nhds x (half_pos hρ)] with y hy
    have hd : ‖y-x‖≤ρ/2 := (by simpa only [Metric.mem_ball,dist_eq_norm] using hy : ‖y-x‖<ρ/2).le
    let Δ := ‖y-x‖/ρ
    have hΔ : 0≤Δ := div_nonneg (norm_nonneg _) hρ.le
    have hΔ₁ : Δ≤1/2 := (div_le_iff₀ hρ).2 (by linarith)
    have hΔρ : ‖y-x‖≤Δ*max ε ‖x‖ := by change ‖y-x‖≤Δ*ρ; unfold Δ; rw [div_mul_cancel₀ _ hρ.ne']
    have h := hsec y x hx Δ hΔ hΔ₁ hΔρ
    exact h.trans_eq (by change A*Δ*w=A*w/ρ*‖y-x‖; unfold Δ; ring)
  refine hderiv.trans ?_
  by_cases hsmall : r≤ε
  · have hρ' : ρ=ε := max_eq_left hsmall
    have hw' : w=ε⁻¹^2*Real.sqrt (ε/r) := if_pos (by linarith)
    have hq : 1≤ε/r := (le_div_iff₀ hr).2 (by linarith)
    have hpow : Real.sqrt (ε/r)≤(ε/r)^(1+σ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
    change A*w/ρ≤4*A*(if r≤ε then ε^(-3:ℝ)*(ε/r)^(1+σ) else r^(-3:ℝ))
    rw [if_pos hsmall,hρ',hw',Real.rpow_neg hε.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    calc
      _ = A*(ε^3)⁻¹*Real.sqrt (ε/r) := by field_simp <;> ring
      _ ≤ A*(ε^3)⁻¹*(ε/r)^(1+σ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hA.le (show 0≤(ε^3)⁻¹*(ε/r)^(1+σ) by positivity)]
  · have hlarge : ε<r := lt_of_not_ge hsmall
    have hρ' : ρ=r := max_eq_right hlarge.le
    change A*w/ρ≤4*A*(if r≤ε then ε^(-3:ℝ)*(ε/r)^(1+σ) else r^(-3:ℝ))
    rw [if_neg hsmall,hρ',Real.rpow_neg hr.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    by_cases hmid : r≤2*ε
    · rw [show w=ε⁻¹^2*Real.sqrt (ε/r) from if_pos hmid]
      have hs : Real.sqrt (ε/r)≤1 := Real.sqrt_le_one.mpr ((div_le_one hr).2 hlarge.le)
      have hsq : r^2≤4*ε^2 := by nlinarith
      have hq : (ε^2)⁻¹≤4*(r^2)⁻¹ := by
        rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc]
        exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
      calc
        _ ≤ A*(ε^2)⁻¹/r := by
          rw [inv_pow]
          apply div_le_div_of_nonneg_right _ hr.le
          calc
            _ = A*((ε^2)⁻¹*Real.sqrt (ε/r)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hs) hA.le
        _ ≤ A*(4*(r^2)⁻¹)/r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hA.le) hr.le
        _ = _ := by field_simp
    · rw [show w=(r^2)⁻¹ from if_neg hmid]
      calc
        _ = A*(r^3)⁻¹ := by field_simp
        _ ≤ _ := by nlinarith [mul_nonneg hA.le (show 0≤(r^3)⁻¹ by positivity)]

end ChaosF.Proofs

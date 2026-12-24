module
public import ChaosF.Section6.Proofs.CoarseShells

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

theorem coarse_shell_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Ω → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (S : Set Ω) (hS : MeasurableSet S)
    (R ρ M : ℝ) (hR : 0 < R) (hρ : R ≤ ρ) (hM : 0 ≤ M)
    (hball : ∀ r, R ≤ r → r ≤ ρ → μ (S ∩ {x | d x ≤ r}) ≤ ENNReal.ofReal (M*r^3)) :
    ∫⁻ x, (S ∩ {x | d x ≤ ρ}).indicator (fun x => ENNReal.ofReal (((R+d x)^2)⁻¹)) x ∂μ ≤
      ENNReal.ofReal (16*M*ρ) := by
  obtain ⟨k,hk,hb⟩ := coarse_shell_integral μ d hd hd0 S hS R ρ M hR hρ hM 2 (by decide) hball
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  norm_num
  have hL : (k:ℝ) ≤ Real.logb 2 (ρ/R)+1 := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hL
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (div_pos (hR.trans_le hρ) hR)] at hpow
  have hsum : (∑ j ∈ Finset.range (k+1), R*(2:ℝ)^j) ≤ 4*ρ := by
    rw [←Finset.mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
    norm_num
    rw [pow_succ]
    have h2 := (le_div_iff₀ hR).mp (show (2:ℝ)^k ≤ 2*ρ/R from hpow.trans_eq (by ring))
    nlinarith
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4*M)).trans_eq (by ring)

theorem coarse_shell_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Ω → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (S : Set Ω) (hS : MeasurableSet S)
    (R ρ M : ℝ) (hR : 0 < R) (hρ : R ≤ ρ) (hM : 0 ≤ M)
    (hball : ∀ r, R ≤ r → r ≤ ρ → μ (S ∩ {x | d x ≤ r}) ≤ ENNReal.ofReal (M*r^3)) :
    ∫⁻ x, (S ∩ {x | d x ≤ ρ}).indicator (fun x => ENNReal.ofReal (((R+d x)^3)⁻¹)) x ∂μ ≤
      ENNReal.ofReal (8*M*(Real.logb 2 (ρ/R)+2)) := by
  obtain ⟨k,hk,hb⟩ := coarse_shell_integral μ d hd hd0 S hS R ρ M hR hρ hM 3 (by decide) hball
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  norm_num
  exact mul_le_mul_of_nonneg_left (by exact hk) (by positivity : 0 ≤ 8*M)

end ChaosF.Proofs

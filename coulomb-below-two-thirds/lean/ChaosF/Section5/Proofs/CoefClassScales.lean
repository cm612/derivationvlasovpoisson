module
public import ChaosF.Section5.Proofs.CoefScales
public import ChaosF.Section5.Proofs.FutureStepScales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

/-- Strict margins for the small near-impulse row estimate:
Nh d²≤1, h d/t_* saves more than 1000η, and both squared
single-edge caps, multiplied by p, are at most h. -/
theorem coef_class_scales (N : ℕ) (hN : 2 ≤ N) :
    (N:ℝ)*scH N*scd N^2≤1 ∧
    scH N*scd N/tStar N≤(N:ℝ)^(-1000*eta) ∧
    likelihoodScale N*(charge N*scH N/(scd N)^2)^2≤scH N ∧
    charge N*scH N/(scd N)^2≤eStar N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
  refine ⟨?_,?_,?_,?_⟩
  · unfold scH scd powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  · unfold scH scd tStar likelihoodScale scTau scRho powScale
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold likelihoodScale charge scH scd powScale
    rw [hq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold eStar a0
    have hh : 0 ≤ scH N := Real.rpow_nonneg hn.le _
    have he : 0 ≤ scD N*likelihoodScale N^(1/3:ℝ) := mul_nonneg (by unfold scD; positivity) (Real.rpow_nonneg (by unfold likelihoodScale; positivity) _)
    rw [mul_add]
    have heq : charge N*scH N/scd N^2=scH N*(charge N/scd N^2) := by ring
    rw [heq]
    exact le_add_of_nonneg_left (mul_nonneg hh he)

theorem coef_class_row_absorb (C : ℝ) (hC : 0≤C) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→C*(scH N*scd N/tStar N)≤1 := by
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C (1000*eta) 1 0 (by norm_num [eta]) one_pos)
  refine ⟨Ns,?_⟩
  intro N hN h2
  exact (mul_le_mul_of_nonneg_left (coef_class_scales N h2).2.1 hC).trans (by simpa only [pow_zero,mul_one,neg_mul] using hNs N hN)

end ChaosF.Proofs

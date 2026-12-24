module
public import ChaosF.Section5.Proofs.CoefClassScales
public import ChaosF.Section5.Proofs.LightGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

/-- Exponent margins for the near and far bad-cover tests. -/
theorem light_scales (N : ℕ) (hN : 2 ≤ N) :
    likelihoodScale N*charge N*(scH N)^2/tStar N ≤ (N:ℝ)^(-7/10:ℝ) ∧
    (N:ℝ)*scH N*(aTh N)^2 ≥ (N:ℝ)^(50*eta) ∧
    (N:ℝ)*(scH N)^2*aTh N ≥ (N:ℝ)^(100000*eta) ∧
    lightMesh N ≤ scH N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
  refine ⟨?_,?_,?_,?_⟩
  · unfold tStar likelihoodScale charge scH scTau scRho powScale
    rw [hq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold aTh tStar likelihoodScale scTau scRho scH powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold aTh tStar likelihoodScale scTau scRho scH powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold lightMesh scH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

theorem light_near_mean_absorb (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ,∀ N ≥ N₀,2 ≤ N→C*(likelihoodScale N*charge N*(scH N)^2/tStar N) ≤ 1 := by
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C (7/10) 1 0 (by norm_num) one_pos)
  refine ⟨Ns,?_⟩
  intro N hN h2
  exact (mul_le_mul_of_nonneg_left (light_scales N h2).1 hC).trans (by simpa only [pow_zero,mul_one,neg_div] using hNs N hN)

end ChaosF.Proofs

module
public import ChaosF.Section5.MidDefs
public import ChaosF.Section5.Proofs.FutureStepScales
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

/-- Strict exponent margins for the large-impulse threshold. In
particular q h/t_*² saves 57.98η, enough for the logarithms. -/
theorem coef_large_scales (N : ℕ) (hN : 2≤N) :
    0<tStar N ∧
    charge N*scH N/(tStar N)^2≤(N:ℝ)^(-50*eta) ∧
    (charge N/scH N)/tStar N≤(N:ℝ)^(-1/10:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
  have ht : 0<tStar N := by unfold tStar likelihoodScale scRho scTau powScale; positivity
  refine ⟨ht,?_,?_⟩
  · unfold charge scH tStar likelihoodScale scTau scRho powScale
    rw [hq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold charge scH tStar likelihoodScale scTau scRho powScale
    rw [hq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

theorem coef_large_absorb (C D : ℝ) (hC : 0≤C) (hD : 0≤D) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      C*logScale N^3*(charge N*scH N/(tStar N)^2)≤1 ∧
      D*(charge N/scH N)≤tStar N := by
  obtain ⟨Nc,hNc⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C (50*eta) 1 3 (by norm_num [eta]) one_pos)
  obtain ⟨Nd,hNd⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small D (1/10) 1 0 (by norm_num) one_pos)
  refine ⟨max Nc Nd,?_⟩
  intro N hN h2
  obtain ⟨ht,hq,hq'⟩ := coef_large_scales N h2
  have hL : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N h2)
  refine ⟨(mul_le_mul_of_nonneg_left hq (by positivity)).trans (by simpa only [logScale,neg_mul] using hNc N (by omega)),?_⟩
  apply (div_le_one ht).1
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hq' hD).trans (by simpa only [pow_zero,mul_one,neg_div] using hNd N (by omega))

theorem coef_tStar_cap (N : ℕ) (hN : 2≤N) : tStar N^2≤scH N/likelihoodScale N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  unfold scH tStar likelihoodScale scTau scRho powScale
  simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

end ChaosF.Proofs

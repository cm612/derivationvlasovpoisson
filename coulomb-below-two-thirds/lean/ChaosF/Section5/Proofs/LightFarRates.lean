module
public import ChaosF.Section5.Proofs.LightScales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

/-- Bernstein exponent lower bound and volume factor upper bound
on every central far shell. -/
theorem light_far_rates (N : ℕ) (hN : 2 ≤ N) (y B : ℝ)
    (hy : scH N ≤ y) (hy1 : y ≤ 1) (hB : aTh N ≤ B) :
    let r := min ((N:ℝ)*y*B^2) ((N:ℝ)*y^2*B)
    (N:ℝ)^(50*eta) ≤ r ∧
      likelihoodScale N*(1/((N:ℝ)*y*B^2)+1/((N:ℝ)*y^2*B))*y^3 ≤ 2*(N:ℝ)^(-1/10:ℝ) := by
  intro r
  obtain ⟨hh,_,_,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have ht := (coef_large_scales N hN).1
  have ha : 0 < aTh N := div_pos ht hh
  have hy0 := hh.trans_le hy
  have hB0 := ha.trans_le hB
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨_,h1,h2,_⟩ := light_scales N hN
  have h2' : (N:ℝ)^(50*eta) ≤ (N:ℝ)^(100000*eta) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  refine ⟨le_min (h1.trans (by gcongr)) ((h2'.trans h2).trans (by gcongr)),?_⟩
  have hA1 : likelihoodScale N/((N:ℝ)*(aTh N)^2) ≤ (N:ℝ)^(-1/10:ℝ) := by
    unfold aTh tStar likelihoodScale scTau scRho scH powScale
    nth_rw 2 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hA2 : likelihoodScale N/((N:ℝ)*aTh N) ≤ (N:ℝ)^(-1/10:ℝ) := by
    unfold aTh tStar likelihoodScale scTau scRho scH powScale
    nth_rw 2 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hTerm1 : likelihoodScale N*y^2/((N:ℝ)*B^2) ≤ likelihoodScale N/((N:ℝ)*(aTh N)^2) := by
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hp.le (by nlinarith : y^2≤1)) (by positivity)).trans
      (div_le_div_of_nonneg_left hp.le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hB 2) hn.le))
  have hTerm2 : likelihoodScale N*y/((N:ℝ)*B) ≤ likelihoodScale N/((N:ℝ)*aTh N) := by
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hp.le hy1) (by positivity)).trans
      (div_le_div_of_nonneg_left hp.le (by positivity) (mul_le_mul_of_nonneg_left hB hn.le))
  calc
    _ = likelihoodScale N*y^2/((N:ℝ)*B^2)+likelihoodScale N*y/((N:ℝ)*B) := by field_simp [hn.ne',hy0.ne',hB0.ne'] <;> ring
    _ ≤ _ := by linarith only [hTerm1,hTerm2,hA1,hA2]

end ChaosF.Proofs

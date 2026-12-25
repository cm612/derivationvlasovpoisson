module
public import ChaosF.Section5.Proofs.CentralDefectOmitScale
public import ChaosF.Section5.Proofs.LightScales

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_cube_basic_powers (N : ℕ) (hN : 2≤N) :
    (N:ℝ)^(-370000*eta)≤aTh N ∧
    bStar' N≤2*(N:ℝ)^(-319000*eta) ∧
    tStar N≤(N:ℝ)^(-630000*eta) ∧
    eStar N≤2*(N:ℝ)^(-519000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hq : 0<charge N := by unfold charge; positivity
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hB₁ : Real.sqrt (likelihoodScale N*charge N/scH N)≤(N:ℝ)^(-319000*eta) := by
    rw [Real.sqrt_eq_rpow]
    unfold likelihoodScale charge scH powScale
    rw [←Real.rpow_neg_one,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hB₂ : likelihoodScale N*charge N/(scH N)^2≤(N:ℝ)^(-319000*eta) := by
    unfold likelihoodScale charge scH powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have ha₀₁ : scH N*(scD N*(likelihoodScale N)^(1/3:ℝ))≤(N:ℝ)^(-519000*eta) := by
    unfold scH scD likelihoodScale powScale
    rw [←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have ha₀₂ : scH N*(charge N/(scd N)^2)≤(N:ℝ)^(-519000*eta) := by
    unfold scH charge scd powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  refine ⟨?_,?_,?_,?_⟩
  · unfold aTh tStar likelihoodScale scRho scTau scH powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_natCast,←Real.rpow_mul hn.le,
      ←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold bStar'; linarith only [hB₁,hB₂]
  · unfold tStar likelihoodScale scRho scTau powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_natCast,←Real.rpow_mul hn.le,
      ←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · unfold eStar a0
    nlinarith only [ha₀₁,ha₀₂]

/-- Uniform powers needed for the two prescribed ball-family means.
The global far level bound is already sufficient; no y-specific
strengthening of the frozen light_rows is used. -/
theorem central_cube_mean_powers (N : ℕ) (hN : 2≤N) :
    (likelihoodScale N*scH N/aTh N)*(bStar' N+(bStar' N)^2)≤6*(N:ℝ)^(-100000*eta) ∧
    likelihoodScale N*charge N*((aTh N)⁻¹+(aTh N)⁻¹^2)≤2*(N:ℝ)^(-100000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hq : 0<charge N := by unfold charge; positivity
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hB : 0≤bStar' N := by unfold bStar'; positivity
  obtain ⟨ha,hB',_,_⟩ := central_cube_basic_powers N hN
  have ha0 : 0<aTh N := (Real.rpow_pos_of_pos hn _).trans_le ha
  have hai : (aTh N)⁻¹≤(N:ℝ)^(370000*eta) := by
    have hh := inv_anti₀ (Real.rpow_pos_of_pos hn _) ha
    rw [←Real.rpow_neg hn.le,show -(-370000*eta)=370000*eta by ring] at hh
    exact hh
  have hph : likelihoodScale N*scH N/aTh N≤(N:ℝ)^(209435*eta) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hai (mul_nonneg hp.le hh.le)).trans_eq ?_
    unfold likelihoodScale scH powScale
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    congr 1; norm_num [eta]
  have hB'' : bStar' N+(bStar' N)^2≤6*(N:ℝ)^(-319000*eta) := by
    have h₁ := pow_le_pow_left₀ hB hB' 2
    have hpow : (N:ℝ)^(-319000*eta)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
    have hh := mul_le_of_le_one_right (Real.rpow_nonneg hn.le (-319000*eta)) hpow
    nlinarith only [hB',h₁,hh]
  refine ⟨?_,?_⟩
  · have hprod := mul_le_mul hph hB'' (add_nonneg hB (sq_nonneg _)) (Real.rpow_nonneg hn.le _)
    refine hprod.trans ?_
    rw [show (N:ℝ)^(209435*eta)*(6*(N:ℝ)^(-319000*eta))=6*((N:ℝ)^(209435*eta)*(N:ℝ)^(-319000*eta)) by ring,←Real.rpow_add hn]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)
  · have hai₂ := pow_le_pow_left₀ (inv_nonneg.mpr ha0.le) hai (2:ℕ)
    have hai' : (N:ℝ)^(370000*eta)≤(N:ℝ)^(740000*eta) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have he : ((N:ℝ)^(370000*eta))^2=(N:ℝ)^(740000*eta) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]; congr 1; ring
    rw [he] at hai₂
    have hh := add_le_add (hai.trans hai') hai₂
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le hq.le)).trans ?_
    unfold likelihoodScale charge
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]
    calc _ = 2*((N:ℝ)^(100315*eta + -1)*(N:ℝ)^(740000*eta)) := by ring
         _ ≤ _ := by rw [←Real.rpow_add hn]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)

end ChaosF.Proofs

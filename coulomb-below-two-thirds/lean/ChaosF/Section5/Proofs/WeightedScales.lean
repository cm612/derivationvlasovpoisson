module
public import ChaosF.Section5.Proofs.FutureFinalScale
public import ChaosF.Section5.Proofs.AvgScaleArithmetic

@[expose] public section
namespace ChaosF.Proofs
open Set Filter

/-- Uniform polynomial bounds for the force-difference coefficient
and the near-price coefficient. The worst cutoff is β=739/1000. -/
theorem weighted_coeff_scales (N : ℕ) (hN : 2≤N) (β : ℝ) (hβ : BetaRange β) :
    CPlus (coreRadius β N) (scH N) (scd N) N≤7*(N:ℝ)^(1/8:ℝ) ∧
    S4.aStep N≤6*(N:ℝ)^(1/4:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hqeq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
  let n : ℝ := N
  let x := n^(-1/4:ℝ)
  have hx : 0<x := Real.rpow_pos_of_pos hn _
  have hh : scH N≤x := by
    unfold scH powScale x n
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have ha : scD N*likelihoodScale N^(1/3:ℝ)≤x := by
    unfold scD likelihoodScale x n
    rw [←Real.rpow_mul hn.le,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hq : charge N/scd N^2≤x := by
    unfold charge scd powScale x n
    rw [hqeq,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have ha0 : a0 (scd N) N≤2*x := by unfold a0; linarith
  have hB₁ : scH N*(charge N/scd N^3)*scH N≤x := by
    unfold scH scd powScale charge x n
    rw [hqeq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hB₂ : scH N*(charge N/scd N^3)*scds N≤x := by
    unfold scH scd scds powScale charge x n
    rw [hqeq]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hA : S4.aOne N≤5*x := by unfold S4.aOne; rw [mul_add]; linarith
  have hNh : (N:ℝ)*scH N^2*x≤n^(1/4:ℝ) := by
    unfold scH powScale x n
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have h1 : 1≤n^(1/4:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  obtain ⟨hhp,hτ,hd,hqp,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  refine ⟨?_,?_⟩
  · have hO : Omega (coreRadius β N) (scH N) N≤2*n^(13/50:ℝ) := by
      unfold Omega coreRadius scH powScale likelihoodScale charge
      have hv : (((N:ℝ)^(((-260880:ℤ):ℝ)*eta))^5*((N:ℝ)⁻¹)^2/
          ((N:ℝ)^(100315*eta)*((N:ℝ)^(-β))^6))^(1/4:ℝ)≤n^(13/50:ℝ) := by
        unfold n
        rw [hqeq]
        simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
        apply Real.rpow_le_rpow_of_exponent_le hn1
        have hβ' := hβ.2
        unfold eta
        norm_num at *
        linarith
      have h1 : 1≤n^(13/50:ℝ) := Real.one_le_rpow hn1 (by norm_num)
      push_cast
      linarith only [hv,h1]
    have hs : Real.sqrt ((N:ℝ)*scH N^3)≤n^(1/8:ℝ) := by
      unfold scH powScale n
      rw [Real.sqrt_eq_rpow]
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    -- For the CPlus term, the sharper -0.258882 exponent is needed.
    let y := n^(-129/500:ℝ)
    have hy : 0<y := Real.rpow_pos_of_pos hn _
    have hh' : scH N≤y := by unfold scH powScale y n; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have ha' : scD N*likelihoodScale N^(1/3:ℝ)≤y := by
      unfold scD likelihoodScale y n
      rw [←Real.rpow_mul hn.le,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hq' : charge N/scd N^2≤y := by
      unfold charge scd powScale y n
      rw [hqeq,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hay : a0 (scd N) N+scH N≤3*y := by unfold a0; linarith
    have hpow : likelihoodScale N*n^(13/50:ℝ)*y≤n^(1/8:ℝ) := by
      unfold likelihoodScale y n
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hOn : 0≤Omega (coreRadius β N) (scH N) N := by unfold Omega; positivity
    have hac : 0≤a0 (scd N) N+scH N := by unfold a0 scD; positivity
    unfold CPlus
    calc
      _ ≤ n^(1/8:ℝ)+likelihoodScale N*(2*n^(13/50:ℝ))*(3*y) := add_le_add hs (mul_le_mul (mul_le_mul_of_nonneg_left hO hp.le) hay hac (by positivity))
      _ = n^(1/8:ℝ)+6*(likelihoodScale N*n^(13/50:ℝ)*y) := by ring
      _ ≤ _ := by linarith
  · unfold S4.aStep
    have h := mul_le_mul_of_nonneg_left hA (show 0≤(N:ℝ)*scH N^2 by positivity)
    have he : (N:ℝ)*scH N^2*(5*x)=5*((N:ℝ)*scH N^2*x) := by ring
    rw [he] at h
    linarith
end ChaosF.Proofs

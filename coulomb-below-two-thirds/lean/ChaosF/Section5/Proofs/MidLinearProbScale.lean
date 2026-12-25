module
public import ChaosF.Section5.Proofs.MidLinearCapScale

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem mid_linear_variance_scale (N : ℕ) (hN : 2≤N) :
    scH N*(charge N/scRho N^2*scTau N^3+scTau N^4)≤
      2*(likelihoodScale N*(scH N)^2)*(N:ℝ)^(-8000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have h₁ : scH N*(charge N/scRho N^2*scTau N^3)≤likelihoodScale N*(scH N)^2*(N:ℝ)^(-8000*eta) := by
    unfold charge scH scRho scTau likelihoodScale powScale
    rw [←Real.rpow_neg_one]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have h₂ : scH N*scTau N^4≤likelihoodScale N*(scH N)^2*(N:ℝ)^(-8000*eta) := by
    unfold scH scTau likelihoodScale powScale
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  linarith only [h₁,h₂]

theorem mid_positive_mean_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    Q.U N*Q.m N/Q.ell^2≤4*scTau N^3*Q.r/Q.ar N^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hmax : max Q.r Q.v≤2*scTau N := max_le hQ.high (by linarith)
  have hmax0 : 0≤max Q.r Q.v := hr.le.trans (le_max_left _ _)
  have he : Q.U N*Q.m N/Q.ell^2=scTau N*Q.r/Q.ar N^2*(max Q.r Q.v)^2 := by
    unfold Piece.U Piece.m Piece.ell charge
    by_cases hv' : Q.r≤Q.v
    · rw [max_eq_right hv',min_eq_right ((div_le_one hv).mpr hv')]
      field_simp
    · rw [max_eq_left (le_of_not_ge hv'),min_eq_left ((one_le_div hv).mpr (le_of_not_ge hv'))]
      field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmax0 hmax 2) (by positivity)).trans_eq (by ring)

theorem mid_linear_omit_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    Q.U N/Q.ell*(1+Q.m N)*min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N) *
      pPlus (scH N) N≤40*(likelihoodScale N*scH N)*(N:ℝ)^(-10000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0≤pPlus (scH N) N := by unfold pPlus muPlus; rw [canon_hc_exact N hN]; unfold likelihoodScale scH powScale; positivity
  have hpp := (canon_row_scales N hN).2.1
  change pPlus (scH N) N≤2*(N:ℝ)^(119251*eta) at hpp
  have ht := mul_le_mul (mid_linear_cap_scale hN hQ) hpp hp (by positivity)
  refine ht.trans ?_
  calc
    _ = 40*scH N*((N:ℝ)^(-30000*eta)*(N:ℝ)^(119251*eta)) := by ring
    _ ≤ _ := by
      unfold likelihoodScale
      rw [show 40*((N:ℝ)^(100315*eta)*scH N)*(N:ℝ)^(-10000*eta)=40*scH N*((N:ℝ)^(100315*eta)*(N:ℝ)^(-10000*eta)) by ring]
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by positivity)

end ChaosF.Proofs

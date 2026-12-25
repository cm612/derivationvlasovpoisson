module
public import ChaosF.Section5.Proofs.MidEndpointAlgebra

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem mid_endpoint_error_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    Q.U N/Q.ell*(1+Q.m N)*scH N^4≤4*(likelihoodScale N*scH N)*(N:ℝ)^(-1/60:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨hU,hUl,hr,har,hra,hρa⟩ := weighted_piece_factor N hN Bs Q hQ
  obtain ⟨hh,hτ,_,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hmax : max Q.r Q.v≤2*scTau N := max_le hQ.high (by linarith)
  have hUl₁ : Q.U N/Q.ell≤2*charge N*scTau N/scRho N^2 :=
    hUl.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le hρa 2))
  have hUl₂ : Q.U N/Q.ell*Q.m N≤2*scTau N^2 := by
    have he : Q.U N/Q.ell*Q.m N=scTau N*max Q.r Q.v*(Q.r^2/Q.ar N^2) := by
      rw [mid_piece_U_div_ell hN hQ]; unfold Piece.m charge; field_simp
    rw [he]
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ hr.le hra 2))).trans ((mul_le_mul_of_nonneg_left hmax hτ.le).trans_eq (by ring))
  have hpow₁ : charge N*scTau N/scRho N^2≤(N:ℝ)^(32000*eta) := by
    unfold charge scTau scRho powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hpow₂ : scTau N^2≤(N:ℝ)^(32000*eta) := by
    unfold scTau powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hUl' : Q.U N/Q.ell*(1+Q.m N)≤4*(N:ℝ)^(32000*eta) := by
    have h₁ := mul_le_mul_of_nonneg_left hpow₁ (show 0≤(2:ℝ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hpow₂ (show 0≤(2:ℝ) by norm_num)
    calc
      _ = Q.U N/Q.ell+Q.U N/Q.ell*Q.m N := by ring
      _ ≤ 2*(charge N*scTau N/scRho N^2)+2*scTau N^2 := add_le_add (hUl₁.trans_eq (by ring)) hUl₂
      _ ≤ _ := by linarith only [h₁,h₂]
  have hpow : (N:ℝ)^(32000*eta)*scH N^4≤(likelihoodScale N*scH N)*(N:ℝ)^(-1/60:ℝ) := by
    unfold scH likelihoodScale powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  calc
    _ ≤ 4*(N:ℝ)^(32000*eta)*scH N^4 := mul_le_mul_of_nonneg_right hUl' (by positivity)
    _ = 4*((N:ℝ)^(32000*eta)*scH N^4) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by ring)

end ChaosF.Proofs

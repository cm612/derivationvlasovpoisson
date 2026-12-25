module
public import ChaosF.Section5.Proofs.CentralCubePowers

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_cube_incidence_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) :
    Q.U N*(1+gStar N*Q.m N)≤3*scH N*(N:ℝ)^(-20000*eta) ∧
    Q.U N/Q.ell*(1+gStar N*Q.m N)≤3*(N:ℝ)^(32000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hq : 0<charge N := by unfold charge; positivity
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hel := (central_ell_eq hN hQ hc).2
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hratio : Q.r/Q.ar N^2≤1/scRho N := by
    apply (div_le_div_iff₀ (by positivity) hρ).mpr
    exact (mul_le_mul (show Q.r≤Q.ar N from le_max_left _ _) (show scRho N≤Q.ar N from le_max_right _ _) hρ.le har.le).trans_eq (by ring)
  have hU₁ : Q.U N≤charge N/scRho N := by
    unfold Piece.U; rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hratio hq.le).trans_eq (by ring)
  have hU₂ : Q.U N*Q.m N≤scTau N*Q.r := by
    have he : Q.U N*Q.m N=scTau N*Q.r*(Q.r^2/Q.ar N^2) := by unfold Piece.U Piece.m charge; field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ hr.le (le_max_left _ _) 2))
  have hUr := hU₂.trans (mul_le_mul_of_nonneg_left (central_radius hN hQ hc) hτ.le)
  have hcost₁ : charge N/scRho N≤scH N*(N:ℝ)^(-20000*eta) := by
    unfold charge scRho scH powScale
    rw [←Real.rpow_neg_one,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hcost₂ : scTau N*rc N≤scH N*(N:ℝ)^(-20000*eta) := by
    unfold rc scTau likelihoodScale scH powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hcost₃ : (N:ℝ)*scH N^3*(scTau N*rc N)≤scH N*(N:ℝ)^(-20000*eta) := by
    unfold rc scTau likelihoodScale scH powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp_rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
    rw [←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hUell : Q.U N/Q.ell≤charge N*scTau N/scRho N^2 := by
    have he : Q.U N/Q.ell=charge N*Q.v/Q.ar N^2 := by unfold Piece.U; rw [hel]; field_simp
    rw [he]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hvτ hq.le) (pow_pos hρ 2)
      (pow_le_pow_left₀ hρ.le (le_max_right _ _) 2)
  have hUellm : Q.U N/Q.ell*Q.m N≤scTau N^2 := by
    have he : Q.U N/Q.ell*Q.m N=scTau N*Q.v*(Q.r^2/Q.ar N^2) := by unfold Piece.U Piece.m charge; rw [hel]; field_simp
    rw [he]
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ hr.le (le_max_left _ _) 2))).trans ((mul_le_mul_of_nonneg_left hvτ hτ.le).trans_eq (by ring))
  have hc₁ : charge N*scTau N/scRho N^2≤(N:ℝ)^(32000*eta) := by
    unfold charge scTau scRho powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hc₂ : scTau N^2≤(N:ℝ)^(32000*eta) := by
    unfold scTau powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hc₃ : (N:ℝ)*scH N^3*scTau N^2≤(N:ℝ)^(32000*eta) := by
    unfold scH scTau powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp_rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  unfold gStar
  constructor
  · have h₃ := (mul_le_mul_of_nonneg_left hUr (show 0≤(N:ℝ)*scH N^3 by positivity)).trans hcost₃
    nlinarith only [hU₁.trans hcost₁,hUr.trans hcost₂,h₃]
  · have h₃ := (mul_le_mul_of_nonneg_left hUellm (show 0≤(N:ℝ)*scH N^3 by positivity)).trans hc₃
    nlinarith only [hUell.trans hc₁,hUellm.trans hc₂,h₃]

end ChaosF.Proofs

module
public import ChaosF.Section5.Proofs.CentralCubePowers
public import ChaosF.Section5.Proofs.CanonRowScales

@[expose] public section
namespace ChaosF.Proofs
open S5

/-- Exact general identity, including the saturated r/v branch. -/
theorem mid_piece_U_div_ell {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    Q.U N/Q.ell=charge N*max Q.r Q.v/Q.ar N^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,_,hv,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  unfold Piece.U Piece.ell
  by_cases hrv : Q.r≤Q.v
  · rw [max_eq_right hrv,min_eq_right ((div_le_one hv).mpr hrv)]
    field_simp
  · rw [max_eq_left (le_of_not_ge hrv),min_eq_left ((one_le_div hv).mpr (le_of_not_ge hrv)),div_one]

/-- A strict all-piece incidence margin for the full coefficient cap.
The two regimes retain the different r-dependent weights; the
margin 30000 eta also exceeds the pPlus/p exponent 18936 eta. -/
theorem mid_linear_cap_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    Q.U N/Q.ell*(1+Q.m N)*
      min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N)≤
      20*scH N*(N:ℝ)^(-30000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hq : 0<charge N := by unfold charge; positivity
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hU : 0≤Q.U N := by unfold Piece.U; positivity
  have hm : 0≤Q.m N := by unfold Piece.m; positivity
  have hmax : max Q.r Q.v≤2*scTau N := max_le hQ.high (by linarith)
  have hmax0 : 0≤max Q.r Q.v := hr.le.trans (le_max_left _ _)
  have hR : 0<R1 N := Real.rpow_pos_of_pos hn _
  have hs : 0≤Real.sqrt (scH N/likelihoodScale N) := Real.sqrt_nonneg _
  have ht : 0≤tStar N := by unfold tStar; positivity
  have he : 0≤eStar N := by unfold eStar a0 charge scD scd powScale; positivity
  have hU₁ : Q.U N≤charge N/scRho N := by
    unfold Piece.U
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hq.le
    rw [←one_div]
    apply (div_le_div_iff₀ (by positivity) hρ).mpr
    simpa only [one_mul, pow_two,mul_comm Q.r (scRho N)] using
      mul_le_mul (show scRho N≤Q.ar N from le_max_right _ _) (show Q.r≤Q.ar N from le_max_left _ _) hr.le har.le
  have hU₂ : Q.U N*Q.m N≤scTau N*Q.r := by
    have he : Q.U N*Q.m N=scTau N*Q.r*(Q.r^2/Q.ar N^2) := by unfold Piece.U Piece.m charge; field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ hr.le (le_max_left _ _) 2))
  have hUl₁ : Q.U N/Q.ell≤2*charge N*scTau N/scRho N^2 := by
    rw [mid_piece_U_div_ell hN hQ]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmax hq.le) (pow_pos hρ 2)
      (pow_le_pow_left₀ hρ.le (le_max_right _ _) 2)).trans_eq (by ring)
  have hUl₂ : Q.U N/Q.ell*Q.m N≤2*scTau N^2 := by
    have he : Q.U N/Q.ell*Q.m N=scTau N*max Q.r Q.v*(Q.r^2/Q.ar N^2) := by
      rw [mid_piece_U_div_ell hN hQ]; unfold Piece.m charge; field_simp
    rw [he]
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ hr.le (le_max_left _ _) 2))).trans
      ((mul_le_mul_of_nonneg_left hmax hτ.le).trans_eq (by ring))
  have hpow₁ : charge N/scRho N≤scH N*(N:ℝ)^(-30000*eta) := by
    unfold charge scRho scH powScale
    rw [←Real.rpow_neg_one,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hpow₂ : scTau N*R1 N≤scH N*(N:ℝ)^(-30000*eta) := by
    unfold scTau R1 scH powScale
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hpow₃ : charge N*scTau N/scRho N^2≤(N:ℝ)^(32000*eta) := by
    unfold charge scTau scRho powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hpow₄ : scTau N^2≤(N:ℝ)^(32000*eta) := by
    unfold scTau powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  obtain ⟨_,_,ht',he'⟩ := central_cube_basic_powers N hN
  have hte : tStar N+eStar N≤3*(N:ℝ)^(-519000*eta) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (show -630000*eta≤-519000*eta by norm_num [eta])
    linarith only [ht'.trans hpow,he']
  have hsmallPow : (N:ℝ)^(32000*eta)*(N:ℝ)^(-519000*eta)≤scH N*(N:ℝ)^(-30000*eta) := by
    unfold scH powScale
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hUl : Q.U N/Q.ell*(1+Q.m N)≤4*(N:ℝ)^(32000*eta) := by
    have h₁ := mul_le_mul_of_nonneg_left hpow₃ (show 0≤(2:ℝ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hpow₄ (show 0≤(2:ℝ) by norm_num)
    calc
      _ = Q.U N/Q.ell+Q.U N/Q.ell*Q.m N := by ring
      _ ≤ 2*(charge N*scTau N/scRho N^2)+2*scTau N^2 := add_le_add (hUl₁.trans_eq (by ring)) hUl₂
      _ ≤ _ := by linarith only [h₁,h₂]
  have hteCost : Q.U N/Q.ell*(1+Q.m N)*(tStar N+eStar N)≤12*scH N*(N:ℝ)^(-30000*eta) := by
    calc
      _ ≤ (4*(N:ℝ)^(32000*eta))*(3*(N:ℝ)^(-519000*eta)) :=
        mul_le_mul hUl hte (add_nonneg ht he) (by positivity)
      _ = 12*((N:ℝ)^(32000*eta)*(N:ℝ)^(-519000*eta)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsmallPow (by norm_num)).trans_eq (by ring)
  by_cases hsmall : Q.r≤R1 N
  · have hcost := hU₂.trans ((mul_le_mul_of_nonneg_left hsmall hτ.le).trans hpow₂)
    calc
      _ ≤ Q.U N/Q.ell*(1+Q.m N)*(Q.ell+tStar N+eStar N) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = Q.U N*(1+Q.m N)+Q.U N/Q.ell*(1+Q.m N)*(tStar N+eStar N) := by field_simp; ring
      _ ≤ _ := by nlinarith only [hU₁.trans hpow₁,hcost,hteCost,show 0≤scH N*(N:ℝ)^(-30000*eta) by positivity]
  have hfar : R1 N≤Q.r := le_of_not_ge hsmall
  have hfarU : Q.U N/Q.ell≤2*charge N*scTau N/R1 N^2 := by
    rw [mid_piece_U_div_ell hN hQ]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmax hq.le) (pow_pos hR 2)
      (pow_le_pow_left₀ hR.le (hfar.trans (le_max_left _ _)) 2)).trans_eq (by ring)
  have hfarPow : charge N*scTau N/R1 N^2≤(N:ℝ)^(-200000*eta) := by
    unfold charge scTau R1 powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hfarPow' : scTau N^2≤(N:ℝ)^(-200000*eta) := by
    unfold scTau powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hfarUl : Q.U N/Q.ell*(1+Q.m N)≤4*(N:ℝ)^(-200000*eta) := by
    have h₁ := mul_le_mul_of_nonneg_left hfarPow (show 0≤(2:ℝ) by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hfarPow' (show 0≤(2:ℝ) by norm_num)
    calc
      _ = Q.U N/Q.ell+Q.U N/Q.ell*Q.m N := by ring
      _ ≤ 2*(charge N*scTau N/R1 N^2)+2*scTau N^2 := add_le_add (hfarU.trans_eq (by ring)) hUl₂
      _ ≤ _ := by linarith only [h₁,h₂]
  have hsB : Real.sqrt (scH N/likelihoodScale N)≤(N:ℝ)^(-180000*eta) := by
    rw [Real.sqrt_eq_rpow]
    unfold scH likelihoodScale powScale
    rw [←Real.rpow_sub hn,←Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hpow : (N:ℝ)^(-200000*eta)*(N:ℝ)^(-180000*eta)≤scH N*(N:ℝ)^(-30000*eta) := by
    unfold scH powScale
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hcost : Q.U N/Q.ell*(1+Q.m N)*Real.sqrt (scH N/likelihoodScale N)≤4*scH N*(N:ℝ)^(-30000*eta) := by
    calc
      _ ≤ (4*(N:ℝ)^(-200000*eta))*(N:ℝ)^(-180000*eta) := mul_le_mul hfarUl hsB hs (by positivity)
      _ = 4*((N:ℝ)^(-200000*eta)*(N:ℝ)^(-180000*eta)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by ring)
  calc
    _ ≤ Q.U N/Q.ell*(1+Q.m N)*(Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = Q.U N/Q.ell*(1+Q.m N)*Real.sqrt (scH N/likelihoodScale N)+Q.U N/Q.ell*(1+Q.m N)*(tStar N+eStar N) := by ring
    _ ≤ _ := by nlinarith only [hcost,hteCost,show 0≤scH N*(N:ℝ)^(-30000*eta) by positivity]

end ChaosF.Proofs

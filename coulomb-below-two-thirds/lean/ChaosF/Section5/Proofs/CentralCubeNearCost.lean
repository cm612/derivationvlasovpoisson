module
public import ChaosF.Section5.Proofs.CentralCubeIncidenceScale

@[expose] public section
namespace ChaosF.Proofs
open S5

/-- The near-cover exceptional bracket is priced using the actual
upper bound on the clipped coefficient, not an absolute velocity cap. -/
theorem central_cube_near_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) :
    Q.U N*(1+gStar N*Q.m N)*(1+(tStar N+eStar N)/Q.ell)≤
      12*scH N*(N:ℝ)^(-20000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hell := (ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc).1
  obtain ⟨_,_,ht,he⟩ := central_cube_basic_powers N hN
  have hx : tStar N+eStar N≤3*(N:ℝ)^(-519000*eta) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show -630000*eta≤-519000*eta by norm_num [eta])
    linarith only [ht.trans h,he]
  have hp : (N:ℝ)^(32000*eta)*(N:ℝ)^(-519000*eta)≤scH N*(N:ℝ)^(-20000*eta) := by
    unfold scH powScale
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hp0 : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hts : 0≤tStar N := by unfold tStar; positivity
  have hes : 0≤eStar N := by unfold eStar a0 charge scD scd powScale; positivity
  obtain ⟨h₁,h₂⟩ := central_cube_incidence_scale hN hQ hc
  have h₃ : (Q.U N/Q.ell*(1+gStar N*Q.m N))*(tStar N+eStar N)≤
      9*scH N*(N:ℝ)^(-20000*eta) := by
    calc
      _ ≤ (3*(N:ℝ)^(32000*eta))*(3*(N:ℝ)^(-519000*eta)) := mul_le_mul h₂ hx (add_nonneg hts hes) (by positivity)
      _ = 9*((N:ℝ)^(32000*eta)*(N:ℝ)^(-519000*eta)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by norm_num)).trans_eq (by ring)
  calc
    _ = Q.U N*(1+gStar N*Q.m N)+(Q.U N/Q.ell*(1+gStar N*Q.m N))*(tStar N+eStar N) := by ring
    _ ≤ _ := by linarith only [h₁,h₃]

end ChaosF.Proofs

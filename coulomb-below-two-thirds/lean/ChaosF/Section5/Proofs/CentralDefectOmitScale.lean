module
public import ChaosF.Section5.Proofs.CentralEdgeScales
public import ChaosF.Section5.Proofs.CanonRowScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

/-- The central shell incidence cap has enough margin for the
larger pPlus omission budget, not merely p. -/
theorem central_omit_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) :
    Q.U N*(1+Q.m N)*pPlus (scH N) N≤4*(likelihoodScale N*scH N)*(N:ℝ)^(-100000*eta) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hq : 0<charge N := by unfold charge; positivity
  have hU : 0≤Q.U N := by unfold Piece.U; positivity
  have hm : 0≤Q.m N := by unfold Piece.m; positivity
  have hp : 0≤pPlus (scH N) N := by unfold pPlus muPlus; rw [canon_hc_exact N hN]; unfold likelihoodScale scH powScale; positivity
  have hratio : Q.r/Q.ar N^2≤1/scRho N := by
    apply (div_le_div_iff₀ (by positivity) hρ).mpr
    exact (mul_le_mul (show Q.r≤Q.ar N from le_max_left _ _) (show scRho N≤Q.ar N from le_max_right _ _) hρ.le har.le).trans_eq (by ring)
  have hU₁ : Q.U N≤charge N/scRho N := by unfold Piece.U; rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hratio hq.le).trans_eq (by ring)
  have hU₂ : Q.U N*Q.m N≤scTau N*Q.r := by
    have he : Q.U N*Q.m N=scTau N*Q.r*(Q.r^2/Q.ar N^2) := by unfold Piece.U Piece.m charge; field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ hr.le (le_max_left _ _) 2))
  have hcost₁ : charge N/scRho N≤(N:ℝ)^(-400000*eta) := by
    unfold charge scRho powScale
    rw [←Real.rpow_neg_one,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hcost₂ : scTau N*rc N≤(N:ℝ)^(-400000*eta) := by
    unfold rc scTau likelihoodScale powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hcost := hU₂.trans ((mul_le_mul_of_nonneg_left (central_radius hN hQ hc) hτ.le).trans hcost₂)
  have htotal : Q.U N*(1+Q.m N)≤2*(N:ℝ)^(-400000*eta) := by nlinarith only [hU₁.trans hcost₁,hcost]
  have hpp := (canon_row_scales N hN).2.1
  change pPlus (scH N) N≤2*(N:ℝ)^(119251*eta) at hpp
  have hprod := mul_le_mul htotal hpp hp (by positivity)
  refine hprod.trans ?_
  have he : 2*(N:ℝ)^(-400000*eta)*(2*(N:ℝ)^(119251*eta))=4*(N:ℝ)^(-280749*eta) := by
    rw [show 2*(N:ℝ)^(-400000*eta)*(2*(N:ℝ)^(119251*eta))=4*((N:ℝ)^(-400000*eta)*(N:ℝ)^(119251*eta)) by ring,←Real.rpow_add hn]
    congr 1; ring
  rw [he]
  unfold likelihoodScale scH powScale
  rw [show 4*((N:ℝ)^(100315*eta)*(N:ℝ)^(((-260880:ℤ):ℝ)*eta))*(N:ℝ)^(-100000*eta)=
    4*((N:ℝ)^(100315*eta)*(N:ℝ)^(((-260880:ℤ):ℝ)*eta)*(N:ℝ)^(-100000*eta)) by ring]
  rw [←Real.rpow_add hn,←Real.rpow_add hn]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by norm_num)

end ChaosF.Proofs

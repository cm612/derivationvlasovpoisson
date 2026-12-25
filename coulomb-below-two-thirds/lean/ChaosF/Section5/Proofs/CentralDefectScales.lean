module
public import ChaosF.Section5.Proofs.CentralEdgeScales
public import ChaosF.Section5.Proofs.VisitGramScale

@[expose] public section
namespace ChaosF.Proofs
open S5

/-- Gram variance for the central signed tests. Strict margins
come separately from the row-square budget and the central radius. -/
theorem central_defect_variance_scale {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) :
    (Q.U N)^2*(Q.m N+Q.m N^2)*(scH N/Q.ell^2+likelihoodScale N)≤
      12*(likelihoodScale N*(scH N)^2)*(N:ℝ)^(-(eta/100)) := by
  let h := scH N
  let p := likelihoodScale N
  let τ := scTau N
  let ρ := scRho N
  let ε := eta/100
  let X := (N:ℝ)^(-ε)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
  have hX : 0<X := Real.rpow_pos_of_pos hn _
  have hX1 : X≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [ε,eta])
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hm : 0≤Q.m N := by unfold Piece.m; positivity
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hscale := visit_gram_scale N hN Q.r Q.v hr hQ.high hv hvτ
  change (Q.U N/Q.ell)^2*(Q.m N+Q.m N^2)≤4*(charge N/ρ^2*τ^3+τ^4) at hscale
  have hA : charge N/ρ^2*τ^3≤p*h*X := by
    unfold charge ρ τ p h X ε scRho scTau likelihoodScale scH powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_natCast,←Real.rpow_mul hn.le,
      ←Real.rpow_sub hn,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hB : τ^4≤p*h*X := by
    unfold τ p h X ε scTau likelihoodScale scH powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hvar1 : (Q.U N)^2*(Q.m N+Q.m N^2)*(h/Q.ell^2)≤8*p*h^2*X := by
    have hb := mul_le_mul_of_nonneg_right hscale hh.le
    have hb' := mul_le_mul_of_nonneg_left (add_le_add hA hB) (show 0≤4*h by positivity)
    calc
      _ = (Q.U N/Q.ell)^2*(Q.m N+Q.m N^2)*h := by ring
      _ ≤ 4*(charge N/ρ^2*τ^3+τ^4)*h := hb
      _ ≤ _ := by nlinarith only [hb']
  have hscale2 := (central_edge_scales hN hQ hc).1
  change Q.U N*(1+Q.m N)≤2*h*X at hscale2
  have hvar2 : (Q.U N)^2*(Q.m N+Q.m N^2)*p≤4*p*h^2*X := by
    have hh := pow_le_pow_left₀ (mul_nonneg hU (by positivity : 0≤1+Q.m N)) hscale2 2
    have hh' := mul_le_mul_of_nonneg_right hh hp.le
    have hcomp : Q.m N+Q.m N^2≤(1+Q.m N)^2 := by nlinarith
    have hcomp' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp (sq_nonneg (Q.U N))) hp.le
    have hx2 : X^2≤X := by rw [pow_two]; exact mul_le_of_le_one_right hX.le hX1
    have hXcost := mul_le_mul_of_nonneg_left hx2 (show 0≤4*p*h^2 by positivity)
    nlinarith only [hh',hcomp',hXcost]
  change _≤12*(p*h^2)*X
  nlinarith only [hvar1,hvar2]

end ChaosF.Proofs

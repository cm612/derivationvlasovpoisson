module
public import ChaosF.Section5.Proofs.CentralEdgeScales

@[expose] public section
namespace ChaosF.Proofs
open Set Classical ChaosF.S5

/-- The exact lag-dependent factors in the three rare expectations
provide a uniform saving at the central power margins. -/
theorem central_rare_mean_scales {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) {Cw Cd Cz Cn K : ℝ}
    (hCw : 0≤Cw) (hCd : 0≤Cd) (hCz : 0≤Cz) (hCn : 0≤Cn) (hK : 0≤K) :
    let h := scH N
    let τ := scTau N
    let p := likelihoodScale N
    let L := logScale N
    let q := charge N
    let M₁ := (N:ℝ)^3*(Cw*Q.m N/N)*(Cd*L^3*q^2*h/Q.ell^2)
    let M₂ := (N:ℝ)^3*(Cn*Q.r^2*(2*K*h)^3/Q.v^2)*(Cd*L^3*q^2*h/Q.ell^2)
    let M₃ := (N:ℝ)^4*(Cw*Q.m N/N)*(Cd*L^3*q^2*h/Q.ell^2)*(Cz*L^3*q^2*h/(Q.ell*Q.tc N))
    (0≤Q.kap N ∧ Q.kap N≤1) ∧
    Q.U N*Q.kap N*M₁≤Cw*Cd*L^3*p*h*(N:ℝ)^(-(eta/100)) ∧
    Q.U N*M₂≤8*Cn*Cd*K^3*L^3*p*h*(N:ℝ)^(-(eta/100)) ∧
    Q.U N*M₃≤Cw*Cd*Cz*L^6*p*h*(N:ℝ)^(-(eta/100)) := by
  intro h τ p L q M₁ M₂ M₃
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hL : 1≤L := mid_logScale_one_le N hN
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hq : 0<q := by unfold q charge; positivity
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  obtain ⟨hell,htc,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc
  have hp' : 0<likelihoodScale N := hp
  have hτ' : 0<scTau N := hτ
  have hρ' : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hts : 0<tStar N := by unfold tStar; positivity
  have ht : 0<Q.tc N := hts.trans_le htc
  have hQr : 0<Q.Qr N := by unfold Piece.Qr; positivity
  have hκ : 0≤Q.kap N ∧ Q.kap N≤1 := by
    unfold Piece.kap
    refine ⟨by positivity,(div_le_one hQr).mpr ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta] : -(eta/100)≤ -(eta/200))).trans hc
  have he := (central_ell_eq hN hQ hc).2
  have hvRat : (Q.v/τ)^2≤1 := pow_le_one₀ (div_nonneg hv.le hτ.le) ((div_le_one hτ).mpr hvτ)
  obtain ⟨_,hkap,hβ,hγ⟩ := central_edge_scales hN hQ hc
  have hK1 : Q.U N*Q.kap N*M₁=Cw*Cd*L^3*p*h*(Q.v/τ)^2*(Q.Qr N*Q.kap N) := by
    unfold M₁ Piece.U Piece.m Piece.Qr q charge h τ p
    rw [he]
    field_simp [hr.ne',hv.ne',har.ne',hτ'.ne',hp'.ne',hn.ne']
  have hK2 : Q.U N*M₂=8*Cn*Cd*K^3*L^3*p*h*(Q.Qr N*(h/τ)^3) := by
    unfold M₂ Piece.U Piece.Qr q charge h τ p
    rw [he]
    field_simp [hr.ne',hv.ne',har.ne',hτ'.ne',hp'.ne',hn.ne']
    ring
  have hK3 : Q.U N*M₃=Cw*Cd*Cz*L^6*p*h*(Q.v/τ)^2*(Q.Qr N*(q*h/(Q.ell*Q.tc N))) := by
    unfold M₃ Piece.U Piece.m Piece.Qr q charge h τ p
    rw [he]
    field_simp [hr.ne',hv.ne',har.ne',hτ'.ne',hp'.ne',hn.ne',ht.ne']
  refine ⟨hκ,?_,?_,?_⟩
  · rw [hK1,hkap]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hvRat) (by positivity)
  · rw [hK2]
    exact mul_le_mul_of_nonneg_left hγ (by positivity)
  · rw [hK3]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hvRat) hβ (by positivity) (by positivity)

end ChaosF.Proofs

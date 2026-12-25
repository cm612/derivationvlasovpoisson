module
public import ChaosF.Section5.Proofs.CentralCubePowers
public import ChaosF.Section5.Proofs.CentralCubeScalar

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_cube_mean_factors {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) (hc : Q.Central N)
    (B : ℝ) (hB : 0≤B) :
    Q.U N*N*Q.m N/Q.ell^3≤N*likelihoodScale N/tStar N ∧
    Q.U N*N*Q.m N*(charge N*scH N/Q.ell^2)≤likelihoodScale N*scH N*Q.Qr N ∧
    Q.Qr N*(scH N*B/Q.ell)≤B/aTh N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hq : 0<charge N := by unfold charge; positivity
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  obtain ⟨hell,htc,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc
  have hts : 0<tStar N := by unfold tStar; positivity
  have hQr : 0<Q.Qr N := by unfold Piece.Qr; positivity
  have hel := (central_ell_eq hN hQ hc).2
  have hX : (N:ℝ)^(-(eta/100))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hkap := (central_edge_scales hN hQ hc).2.1
  refine ⟨?_,?_,?_⟩
  · have he : Q.U N*N*Q.m N/Q.ell^3=N*scTau N*Q.v^3/Q.ar N^2 := by
      unfold Piece.U Piece.m charge; rw [hel]; field_simp
    rw [he]
    apply (div_le_div_iff₀ (by positivity) hts).mpr
    have h1 : Q.v^3≤scTau N^3 := pow_le_pow_left₀ hv.le hvτ 3
    have h2 : scRho N^2≤Q.ar N^2 := pow_le_pow_left₀ hρ.le (le_max_right _ _) 2
    have hts' : scTau N^4*tStar N=(N:ℝ)^(-(eta/100))*likelihoodScale N*scRho N^2 := by unfold tStar; field_simp
    have hh := mul_le_mul_of_nonneg_left h1 (show 0≤(N:ℝ)*scTau N*tStar N by positivity)
    have hxρ := mul_le_mul hX h2 (sq_nonneg (scRho N)) (by positivity : 0≤(1:ℝ))
    have hpp := mul_le_mul_of_nonneg_left hxρ (show 0≤(N:ℝ)*likelihoodScale N by positivity)
    nlinarith only [hh, hpp, show (N:ℝ)*scTau N*scTau N^3*tStar N=(N:ℝ)*((N:ℝ)^(-(eta/100))*likelihoodScale N*scRho N^2) by rw [←hts']; ring]
  · have he : Q.U N*N*Q.m N*(charge N*scH N/Q.ell^2)=
      likelihoodScale N*scH N*Q.Qr N*(Q.v/scTau N)^2 := by
      unfold Piece.U Piece.m Piece.Qr charge; rw [hel]; field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (div_nonneg hv.le hτ.le) ((div_le_one hτ).mpr hvτ))
  · have hκ : 0≤Q.kap N := by unfold Piece.kap; positivity
    have htsle : tStar N/Q.ell≤Q.kap N := (div_le_iff₀ hell).mpr (by simpa only [Piece.tc] using htc)
    have h₁ := mul_le_mul_of_nonneg_left htsle hQr.le
    rw [hkap] at h₁
    have h₂ := h₁.trans hX
    have haTh : 0<aTh N := div_pos hts hh
    apply (le_div_iff₀ haTh).mpr
    have he : Q.Qr N*(scH N*B/Q.ell)*aTh N= B*(Q.Qr N*(tStar N/Q.ell)) := by unfold aTh; field_simp
    rw [he]; exact mul_le_of_le_one_right hB h₂

end ChaosF.Proofs

module
public import ChaosF.Section5.Proofs.VisitWeightMain
public import ChaosF.Section5.MidDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Classical ChaosF.S5

/-- At the central scales of ball_visits, the edge threshold is above
the global large-coefficient threshold and the conditional square row
has at most logarithmic expectation. These are strict scale margins. -/
theorem ball_visit_central_scales {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hrc : Q.r≤rc N) (hcentral : Q.Central N) :
    0<Q.ell ∧ tStar N≤Q.tc N ∧ charge N*scH N/Q.ell^2≤1 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have har : 0<Q.ar N := hρ.trans_le (le_max_right _ _)
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hrcτ : rc N≤scTau N := by
    unfold rc scTau likelihoodScale powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hrτ : Q.r≤scTau N := hrc.trans hrcτ
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hlell : Q.r/scTau N≤Q.ell := le_min ((div_le_one hτ).mpr hrτ)
    (div_le_div_of_nonneg_left hr.le hv hvτ)
  have he : Q.Qr N>0 := by unfold Piece.Qr; positivity
  have htc : tStar N≤Q.tc N := by
    unfold tStar Piece.tc Piece.kap Piece.Qr
    have h1 : (N:ℝ)^(-(eta/100)) / (scTau N^3*Q.r/(likelihoodScale N*Q.ar N^2)) * Q.ell ≥
      (N:ℝ)^(-(eta/100)) / (scTau N^3*Q.r/(likelihoodScale N*Q.ar N^2)) * (Q.r/scTau N) :=
      mul_le_mul_of_nonneg_left hlell (by positivity)
    have h2 : (N:ℝ)^(-(eta/100)) / (scTau N^3*Q.r/(likelihoodScale N*Q.ar N^2)) * (Q.r/scTau N)=
      (N:ℝ)^(-(eta/100))*likelihoodScale N*Q.ar N^2/scTau N^4 := by field_simp
    rw [h2] at h1
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ.le (le_max_right _ _) 2) (by positivity)) (by positivity)).trans h1
  let e₀ := (N:ℝ)^(-(eta/200))*likelihoodScale N*scRho N^2/scTau N^4
  have he₀ : 0<e₀ := by dsimp [e₀]; positivity
  have hcent := hcentral
  unfold Piece.Central Piece.Qr at hcent
  have hc := (le_div_iff₀ (show 0<likelihoodScale N*Q.ar N^2 by positivity)).mp hcent
  have hρle : scRho N ^ 2 ≤ Q.ar N^2 := pow_le_pow_left₀ hρ.le (le_max_right _ _) 2
  have hε : e₀≤Q.r/scTau N := by
    dsimp [e₀]
    apply (div_le_div_iff₀ (by positivity) hτ).mpr
    have hc' := mul_le_mul_of_nonneg_left hρle (show 0≤(N:ℝ)^(-(eta/200))*likelihoodScale N by positivity)
    have hc₀ : (N:ℝ)^(-(eta/200))*likelihoodScale N*Q.ar N^2≤scTau N^3*Q.r := by nlinarith only [hc]
    nlinarith only [mul_le_mul_of_nonneg_right (hc'.trans hc₀) hτ.le]
  have hlow : e₀≤Q.ell := hε.trans hlell
  have hepow : charge N*scH N≤e₀^2 := by
    dsimp [e₀]
    unfold charge scH scTau scRho likelihoodScale powScale
    rw [←Real.rpow_neg_one]
    simp_rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    rw [←Real.rpow_mul hn.le]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta]
  exact ⟨hell,htc,(div_le_one (by positivity)).mpr (hepow.trans (pow_le_pow_left₀ he₀.le hlow 2))⟩

end ChaosF.Proofs

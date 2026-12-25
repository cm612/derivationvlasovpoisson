module
public import ChaosF.Section5.Proofs.CentralEdgeRows

@[expose] public section
namespace ChaosF.Proofs
open Set Classical ChaosF.S5

/-- Central radii are at most the step scale, so the lag-dependent
spatial rescaling is the quotient r/v without saturation. -/
theorem central_ell_eq {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) : Q.r≤scH N ∧ Q.ell=Q.r/Q.v := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hrc : rc N≤scH N := by
    unfold rc scH scTau likelihoodScale powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hr := (central_radius hN hQ hc).trans hrc
  have hv : scH N≤Q.v := by rcases hQ.lag with ⟨_,hv⟩|⟨h₁,h₂,_,_⟩; exact hv.ge; exact h₁.trans h₂.le
  have hv' : 0<Q.v := (Real.rpow_pos_of_pos hn _).trans_le hv
  exact ⟨hr,min_eq_right ((div_le_one hv').mpr (hr.trans hv))⟩

/-- Scale margins for the sparse coincidence budget. These estimates
have no probabilistic inputs and keep the actual lag of the piece. -/
theorem central_edge_scales {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N) :
    Q.U N*(1+Q.m N)≤2*scH N*(N:ℝ)^(-(eta/100)) ∧
    Q.Qr N*Q.kap N=(N:ℝ)^(-(eta/100)) ∧
    Q.Qr N*(charge N*scH N/(Q.ell*Q.tc N))≤(N:ℝ)^(-(eta/100)) ∧
    Q.Qr N*(scH N/scTau N)^3≤(N:ℝ)^(-(eta/100)) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hq : 0<charge N := by unfold charge; positivity
  have hQr : 0<Q.Qr N := by unfold Piece.Qr; positivity
  have hk : 0<Q.kap N := by unfold Piece.kap; positivity
  obtain ⟨hell,htc,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc
  have hts : 0<tStar N := by unfold tStar; positivity
  have ht : 0<Q.tc N := hts.trans_le htc
  have hU : 0<Q.U N := by unfold Piece.U; positivity
  have hm : 0<Q.m N := by unfold Piece.m; positivity
  have har2 : Q.r^2≤Q.ar N^2 := pow_le_pow_left₀ hr.le (le_max_left _ _) 2
  have harρ : scRho N≤Q.ar N := le_max_right _ _
  have hratio : Q.r/Q.ar N^2≤1/scRho N := by
    apply (div_le_div_iff₀ (by positivity) hρ).mpr
    exact (mul_le_mul (show Q.r≤Q.ar N from le_max_left _ _) harρ hρ.le har.le).trans_eq (by ring)
  have hU₁ : Q.U N≤charge N/scRho N := by
    unfold Piece.U
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hratio hq.le).trans_eq (by ring)
  have hU₂ : Q.U N*Q.m N≤scTau N*Q.r := by
    have he : Q.U N*Q.m N=scTau N*Q.r*(Q.r^2/Q.ar N^2) := by unfold Piece.U Piece.m charge; field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr har2)
  have hcost₁ : charge N/scRho N≤scH N*(N:ℝ)^(-(eta/100)) := by
    unfold charge scRho scH powScale
    rw [←Real.rpow_neg_one,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hcost₂ : scTau N*rc N≤scH N*(N:ℝ)^(-(eta/100)) := by
    unfold rc scTau likelihoodScale scH powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hcost₃ := hU₂.trans ((mul_le_mul_of_nonneg_left (central_radius hN hQ hc) hτ.le).trans hcost₂)
  have hkap : Q.Qr N*Q.kap N=(N:ℝ)^(-(eta/100)) := by unfold Piece.kap; field_simp
  refine ⟨?_,hkap,?_,?_⟩
  · nlinarith only [hU₁.trans hcost₁,hcost₃]
  · have he : Q.Qr N*(charge N*scH N/(Q.ell*Q.tc N))=
        (N:ℝ)^(-(eta/100))*(charge N*scH N/(Q.tc N)^2) := by
      have htEq : Q.tc N=Q.kap N*Q.ell := rfl
      rw [htEq]
      field_simp
      nlinarith only [hkap]
    rw [he]
    apply mul_le_of_le_one_right (by positivity)
    apply (div_le_one (by positivity)).mpr
    have hpow : charge N*scH N≤tStar N^2 := by
      unfold charge scH tStar likelihoodScale scRho scTau powScale
      rw [←Real.rpow_neg_one,←Real.rpow_add hn]
      simp_rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
      rw [←Real.rpow_mul hn.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    exact hpow.trans (pow_le_pow_left₀ hts.le htc 2)
  · have hQrB : Q.Qr N≤scTau N^3/(likelihoodScale N*scRho N) := by
      unfold Piece.Qr
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh := (div_le_div_iff₀ (by positivity : 0<Q.ar N^2) hρ).mp hratio
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤scTau N^3*likelihoodScale N by positivity)]
    apply (mul_le_mul_of_nonneg_right hQrB (by positivity)).trans
    have he : scTau N^3/(likelihoodScale N*scRho N)*(scH N/scTau N)^3=
        scH N^3/(likelihoodScale N*scRho N) := by field_simp
    rw [he]
    unfold scH likelihoodScale scRho powScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

end ChaosF.Proofs

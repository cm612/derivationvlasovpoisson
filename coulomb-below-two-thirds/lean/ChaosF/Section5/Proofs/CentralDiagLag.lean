module
public import ChaosF.Section5.Proofs.CentralDiagArith

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5

/-- Both choices of the frozen lag have a uniform log-weighted
opposite-time integration bound at the actual lag scale. -/
theorem central_diag_lag {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    (∫ s in (0:ℝ)..scH N,∫ u in Q.v₀..Q.v,((Q.r+s+u)^2)⁻¹)≤
      6*logScale N*scH N/Q.v := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hh1 : scH N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hL : 1≤logScale N := mid_logScale_one_le N hN
  rcases hQ.lag with ⟨h₀,hv⟩ | ⟨h₀,huv,hvu,hvτ⟩
  · rw [h₀,hv]
    refine (central_diag_initial_integral Q.r (scH N) hr hh.le).trans ?_
    have hpow : Q.r⁻¹≤(N:ℝ)^(5:ℝ) := by
      have h := inv_anti₀ (Real.rpow_pos_of_pos hn _) hQ.low
      rw [←Real.rpow_neg hn.le,neg_neg] at h
      exact h
    have hR : (Q.r+scH N)/Q.r≤2*(N:ℝ)^(5:ℝ) := by
      rw [add_div,div_self hr.ne']
      have he : scH N/Q.r≤(N:ℝ)^(5:ℝ) := (mul_le_of_le_one_left (inv_nonneg.mpr hr.le) hh1).trans hpow
      have hN5 : 1≤(N:ℝ)^(5:ℝ) := Real.one_le_rpow hn1 (by norm_num)
      linarith
    have hlog := Real.log_le_log (by positivity : 0<(Q.r+scH N)/Q.r) hR
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (N:ℝ)^(5:ℝ)≠0),Real.log_rpow hn] at hlog
    have he : logScale N=Real.log 2+Real.log N := by unfold logScale RepulsiveChaos.logScale; rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hn.ne']
    rw [mul_div_assoc,div_self hh.ne',mul_one,he]
    linarith [Real.log_nonneg hn1,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  · have hv : 0<Q.v := hh.trans_le (h₀.trans huv.le)
    exact (central_diag_dyadic_integral Q.r (scH N) Q.v₀ Q.v hr hh.le hv huv.le hvu).trans (by
      apply div_le_div_of_nonneg_right _ hv.le
      nlinarith only [mul_le_mul_of_nonneg_right hL hh.le,hh.le])

end ChaosF.Proofs

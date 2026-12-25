module
public import ChaosF.Section5.Proofs.CentralDiagLag
public import ChaosF.Section5.Proofs.BallVisitCentralScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Set MeasureTheory

/-- The effective lag in the noncentral diagonal estimate is
max(r,v), accounting for the saturated ell=1 branch. -/
theorem mid_diag_lag {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    (∫ s in (0:ℝ)..scH N,∫ u in Q.v₀..Q.v,((Q.r+s+u)^2)⁻¹)≤
      6*logScale N*scH N/max Q.r Q.v := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hv₀,hvv,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hL : 1≤logScale N := mid_logScale_one_le N hN
  by_cases h : Q.r≤Q.v
  · rw [max_eq_right h]; exact central_diag_lag hN hQ
  rw [max_eq_left (le_of_not_ge h)]
  have hinner (s : ℝ) (hs : 0≤s) :
      (∫ u in Q.v₀..Q.v,((Q.r+s+u)^2)⁻¹)≤(Q.v-Q.v₀)*(Q.r^2)⁻¹ := by
    have hle : (∫ u in Q.v₀..Q.v,((Q.r+s+u)^2)⁻¹)≤∫ _u in Q.v₀..Q.v,(Q.r^2)⁻¹ := by
      rw [intervalIntegral.integral_of_le hvv,intervalIntegral.integral_of_le hvv]
      exact integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _=>by positivity)
        (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu=>by
          exact inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le (by linarith [hu.1]) 2))
    exact hle.trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul])
  have hl : (∫ s in (0:ℝ)..scH N,∫ u in Q.v₀..Q.v,((Q.r+s+u)^2)⁻¹)≤∫ _s in (0:ℝ)..scH N,(Q.v-Q.v₀)*(Q.r^2)⁻¹ := by
    rw [intervalIntegral.integral_of_le hh.le,intervalIntegral.integral_of_le hh.le]
    exact integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>intervalIntegral.integral_nonneg hvv (fun u _=>by positivity))
      (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>hinner s hs.1.le)
  have hI := hl.trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero])
  refine hI.trans ?_
  have hlag : Q.v-Q.v₀≤Q.r := by linarith
  have hb : (Q.v-Q.v₀)*(Q.r^2)⁻¹≤1/Q.r := by
    calc _ ≤ Q.r*(Q.r^2)⁻¹ := mul_le_mul_of_nonneg_right hlag (by positivity)
         _ = _ := by field_simp
  calc
    _ ≤ scH N*(1/Q.r) := mul_le_mul_of_nonneg_left hb hh.le
    _ = 1*(scH N/Q.r) := by ring
    _ ≤ (6*logScale N)*(scH N/Q.r) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end ChaosF.Proofs

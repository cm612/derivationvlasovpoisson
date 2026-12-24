module
public import ChaosF.Section5.Proofs.FutureStepScales
public import ChaosF.Section5.Proofs.FutureVisitDom
public import ChaosF.Section5.Proofs.MidDyadicCount

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S3

/-- The enlarged visit ball has radius below d for all thin shells,
uniformly in the choice of shell. -/
theorem future_enlarged_radius (A : ℝ) (_hA : 1≤A) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 → A*r≤scd N := by
  obtain ⟨N₀,hN₀⟩ := sp_absorb (A^2) (158688*eta) (by norm_num [eta])
  refine ⟨N₀,?_⟩
  intro N hN h2 r hr hm
  obtain ⟨hh,hτ,hd,_,_,_,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hscale : (N:ℝ)*scTau N*scd N^2=(N:ℝ)^(158688*eta) := by
    rw [scTau,scd,powScale,powScale,← Real.rpow_natCast,← Real.rpow_mul hn.le]
    nth_rw 1 [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    congr 1
    norm_num [eta]
  have hA' : A^2≤(N:ℝ)*scTau N*scd N^2 := hscale ▸ hN₀ N hN
  by_contra! h
  have hlt := pow_lt_pow_left₀ h hd.le (by norm_num : 2≠0)
  have hx := mul_lt_mul_of_pos_left hlt (mul_pos hn hτ)
  have hy := mul_le_mul_of_nonneg_left hm (sq_nonneg A)
  nlinarith only [hx,hy,hA']

/-- The actual inverse cutoff and relative-speed cutoff use just
polylogarithmically many dyadic bins. -/
theorem future_step_bins (N : ℕ) (hN : 2≤N) :
    let U := 20*logScale N^2
    let b := scd N/scH N
    1≤U ∧ 0<b ∧ b≤1 ∧ |Real.log (scd N)|≤logScale N ∧
      ∃ K : ℕ, U/b<(2:ℝ)^K ∧ (K:ℝ)≤120*logScale N^2 := by
  dsimp only
  obtain ⟨hh,_,hd,_,_,_,hdh,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hl := mid_logScale_one_le N hN
  have hlN : Real.log (N:ℝ)≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_le_log hn
    linarith
  have hln : 0≤Real.log (N:ℝ) := Real.log_nonneg hn1
  let U := 20*logScale N^2
  let b := scd N/scH N
  have hU : 1≤U := by unfold U; nlinarith
  have hb : 0<b := div_pos hd hh
  have hb1 : b≤1 := (div_le_one hh).2 hdh
  have hdlog : |Real.log (scd N)|≤logScale N := by
    rw [scd,powScale,Real.log_rpow hn]
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num [eta]) hln)]
    norm_num [eta]
    linarith only [hlN,hln]
  have hblog : |Real.log b|≤logScale N := by
    unfold b
    rw [Real.log_div hd.ne' hh.ne',scd,scH,powScale,powScale,Real.log_rpow hn,Real.log_rpow hn]
    norm_num [eta]
    rw [abs_of_nonpos (by linarith only [hln])]
    linarith only [hlN,hln]
  have hratio : 0<b/U := div_pos hb (zero_lt_one.trans_le hU)
  have hratio1 : b/U≤1 := (div_le_one (zero_lt_one.trans_le hU)).2 (hb1.trans hU)
  obtain ⟨K,_,hK,_,hKl⟩ := future_matrix_dyadic (b/U) hratio hratio1
  have hlogU : |Real.log U|≤U := by
    rw [abs_of_nonneg (Real.log_nonneg hU)]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hU)]
  have hlog : |Real.log (b/U)|≤logScale N+U := by
    rw [Real.log_div hb.ne' (zero_lt_one.trans_le hU).ne']
    exact (abs_sub _ _).trans (add_le_add hblog hlogU)
  refine ⟨hU,hb,hb1,hdlog,K,?_,?_⟩
  · have h := div_pos (zero_lt_one.trans_le hU) hb
    have he : 2/(b/U)=2*(U/b) := by field_simp
    have h' : U/b<2/(b/U) := by rw [he]; linarith
    change U/b<(2:ℝ)^K
    exact h'.trans_le hK
  · have h := hKl.trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (by norm_num : (0:ℝ)≤5))
    have hsq : logScale N≤logScale N^2 := by nlinarith
    unfold U at h
    nlinarith only [h,hsq,hl,show 1≤logScale N^2 by nlinarith]
end ChaosF.Proofs

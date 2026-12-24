module
public import ChaosF.Section5.Proofs.FutureInternalScales

@[expose] public section
namespace ChaosF.Proofs

/-- All elementary powers needed by the future-visit proof, with the
actual frozen Section 5 scales. -/
theorem future_step_scales (N : ℕ) (hN : 2≤N) :
    let h := scH N
    let τ := scTau N
    let d := scd N
    let q := charge N
    let p := likelihoodScale N
    0<h ∧ 0<τ ∧ 0<d ∧ 0<q ∧ 0<p ∧ h≤τ ∧ d≤h ∧ h≤1 ∧ τ≤1 ∧
      h^2≤d ∧ 1≤(N:ℝ)*τ*d^2 ∧ 1≤q/(h*d^2) ∧ h^3≤p*d^2 := by
  dsimp only
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hd : 0<scd N := Real.rpow_pos_of_pos hn _
  have hq : 0<charge N := by unfold charge; positivity
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  refine ⟨hh,hτ,hd,hq,hp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [scH,scTau,powScale,eta])
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [scd,scH,powScale,eta])
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [scH,powScale,eta])
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [scTau,powScale,eta])
  · rw [scH,scd,powScale,powScale,← Real.rpow_natCast,← Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [scTau,scd,powScale,powScale,← Real.rpow_natCast,← Real.rpow_mul hn.le]
    nth_rw 1 [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    exact Real.one_le_rpow hn1 (by norm_num [eta])
  · rw [charge,← Real.rpow_neg_one,scH,scd,powScale,powScale,← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_add hn,← Real.rpow_sub hn]
    exact Real.one_le_rpow hn1 (by norm_num [eta])
  · rw [scH,scd,powScale,powScale,likelihoodScale,← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

/-- Thin shells m≤1 have radius at most d. This follows from the
strict power gap 1-τExponent-2dExponent>0. -/
theorem future_step_radius (N : ℕ) (hN : 2≤N) (r : ℝ) (hr : 0<r)
    (hm : (N:ℝ)*scTau N*r^2≤1) : r≤scd N := by
  obtain ⟨_,hτ,hd,_,_,_,_,_,_,_,hscale,_,_⟩ := future_step_scales N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  by_contra! h
  have hlt := pow_lt_pow_left₀ h hd.le (by norm_num : 2≠0)
  have hh := mul_lt_mul_of_pos_left hlt (mul_pos hn hτ)
  linarith

/-- The p-part of the exterior matrix energy costs no more than the
last, already permitted, error term in (w:gain). -/
theorem future_step_exterior_absorb (N : ℕ) (hN : 2≤N) :
    scH N^2*Real.sqrt (scH N)*(charge N/scd N^3)*Real.sqrt (likelihoodScale N)≤
      scH N*likelihoodScale N*(charge N/scd N^2) := by
  obtain ⟨hh,hτ,hd,hq,hp,_,_,_,_,_,_,_,hscale⟩ := future_step_scales N hN
  have hsq : (scH N*Real.sqrt (scH N))^2≤(scd N*Real.sqrt (likelihoodScale N))^2 := by
    rw [mul_pow,Real.sq_sqrt hh.le,mul_pow,Real.sq_sqrt hp.le]
    rw [mul_comm (scd N^2),← pow_succ]
    exact hscale
  have hh' := (pow_le_pow_iff_left₀ (by positivity : 0≤scH N*Real.sqrt (scH N))
    (by positivity : 0≤scd N*Real.sqrt (likelihoodScale N)) (by norm_num : 2≠0)).mp hsq
  have hs := mul_le_mul_of_nonneg_right hh' (show 0≤scH N*(charge N/scd N^3)*Real.sqrt (likelihoodScale N) by positivity)
  calc
    _ = (scH N*Real.sqrt (scH N))*(scH N*(charge N/scd N^3)*Real.sqrt (likelihoodScale N)) := by ring
    _ ≤ _ := hs
    _ = _ := by
      have he := Real.sq_sqrt hp.le
      field_simp
      nlinarith only [he]

end ChaosF.Proofs

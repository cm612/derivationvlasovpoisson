module
public import RieszChaos.ProofsB.Cut.SymShiftN5
public import RieszChaos.ProofsB.Cut.SymN5Scale
public import RieszChaos.ProofsB.Cut.SymDrift
public import RieszChaos.ProofsB.Cut.SymSpatialActual
public import RieszChaos.ProofsB.M3.DriftRows
public import RieszChaos.ProofsB.M3.SpatialRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_sym_N5_drift_closed (D : CutTrial) (ρ : ℕ→ℝ) (hsy : cut_sym_data D ρ)
    (hfix : cut_sym_fixed D ρ) : cut_sym_shift_part D ρ 0 := by
  let hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  let sc := expScalesCoulomb
  have hdα : ∀ z∈cut_coul_midpoint_window,(expScalesCoulomb z).d ≤ 2-2 := by
    intro z _
    norm_num [expScalesCoulomb,expScales]
  apply cut_sym_uniform_E2_drift D ρ hsy hfix hsc hdα
  intro η hη
  have hα : IsRieszExponent 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨C, hC, hjet⟩ := cut_sym_shell_flow_jets D ρ hsy hη
  obtain ⟨W, hW, hW1, Q, hQ, hrows⟩ :=
    mthree_drift_rows hsy.base hα D.hχ hsy.frame zero_le_one
  obtain ⟨Ch, hCh, Hh⟩ := hsc.h_little
  have hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh hW
  refine ⟨Q*C, by positivity, ?_⟩
  filter_upwards [hsc.positive_lengths, hsc.r_le_h, Hh, hsmall, hjet, eventually_ge_atTop (2 : ℕ)]
    with N hp hrh hh hsmall' hj hN z hz s hs
  have hn : 1 ≤ N := by omega
  let a := sc z
  have hr : 0 < a.r N := (hp z hz).1
  have hhpos : 0 < a.h N := (hp z hz).2.1
  have hh' : a.h N ≤ W := by
    exact (by simpa only [mul_one] using hh z hz : a.h N ≤ Ch * (N : ℝ) ^ (-hsc.delta)).trans hsmall'
  let P := C*(N:ℝ)^η
  have hP : 0 ≤ P := by unfold P; positivity
  have hscaled := cut_sym_scale_rows hP
    (cut_sym_drift_factor 2 P (a.r N) (a.h N) D.flow.Φ s)
    (hrows a.d (hsc.d_nonneg z hz) (hdα z hz) (a.r N) (a.h N) s hr (hrh z hz) hh' hs)
  obtain ⟨hpd, hpm, hgm, hgc, hDm, hB, hg, hD⟩ :=
    cut_sym_drift_pointwise D ρ hsy N (r:=a.r N) (s:=s) hP
      (fun u hu x y => by
        simpa only [mthree_major] using hj _ hr s hs u hu x y) hr (hrh z hz) (hh'.trans hW1) hs
  refine ⟨hpd, hpm, hgm, hgc, hDm, hB, ?_⟩
  let p := micTriDrift D.T (a.h N) (cut_sym_Q D ρ N (a.r N)) D.flow.Φ s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1, v) j) i.2
  let H (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
  have Hrows := mthree_drift_rows_lift (G := fun i j => ‖g i j‖) (D := fun i j => ‖H i j‖)
    (E := mthree_drift_envelope 2 P (a.r N) (a.h N) D.flow.Φ s) (a := a) (μ := vlasovMeasure D.g s)
    hgm.norm hDm.norm (fun i j => norm_nonneg (g i j)) (fun i j => norm_nonneg (H i j)) (mul_nonneg hQ hP) (le_refl (0:ℝ)) hn hr hhpos hg
    (fun i j => (hD i j).trans (mthree_drift_second_le hP hr (hrh z hz) D.flow.Φ i j))
    hscaled
  simpa only [Real.rpow_zero,mul_one,P,mul_assoc] using Hrows

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_sym_N5_spatial_closed (D : CutTrial) (ρ : ℕ→ℝ) (hsy : cut_sym_data D ρ)
    (hfix : cut_sym_fixed D ρ) : cut_sym_shift_part D ρ 1 := by
  let hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  let sc := expScalesCoulomb
  have hdα : ∀ z∈cut_coul_midpoint_window,(expScalesCoulomb z).d ≤ 2-2 := by
    intro z _
    norm_num [expScalesCoulomb,expScales]
  apply cut_sym_uniform_E2_spatial D ρ hsy hfix hsc hdα
  intro η hη
  have hα : IsRieszExponent 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨C, hC, hjet⟩ := cut_sym_spatial_actual D ρ hsy hfix hη
  obtain ⟨W, hW, hW1, Q, hQ, hrows⟩ :=
    mthree_spatial_rows hsy.base hα D.hχ hsy.frame zero_le_one
  obtain ⟨Ch, hCh, Hh⟩ := hsc.h_little
  have hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh hW
  refine ⟨Q*C, by positivity, ?_⟩
  filter_upwards [hsc.positive_lengths, hsc.r_le_h, Hh, hsmall, hjet, eventually_ge_atTop (2 : ℕ)]
    with N hp hrh hh hsmall' hj hN z hz s hs
  have hn : 1 ≤ N := by omega
  let a := sc z
  have hr : 0 < a.r N := (hp z hz).1
  have hhpos : 0 < a.h N := (hp z hz).2.1
  have hh' : a.h N ≤ W := by
    exact (by simpa only [mul_one] using hh z hz : a.h N ≤ Ch * (N : ℝ) ^ (-hsc.delta)).trans hsmall'
  let P := C*(N:ℝ)^η
  have hP : 0 ≤ P := by unfold P; positivity
  have hscaled := cut_sym_scale_rows hP
    (cut_sym_spatial_factor 2 P (a.r N) (a.h N) D.flow.Φ s)
    (hrows a.d (hsc.d_nonneg z hz) (hdα z hz) (a.r N) (a.h N) s hr (hrh z hz) hh' hs)
  obtain ⟨hpd, hpm, hgm, hgc, hDm, hB, hg, hD⟩ :=
    hj _ _ _ hr (hrh z hz) (hh'.trans hW1) hs
  refine ⟨hpd, hpm, hgm, hgc, hDm, hB, ?_⟩
  let p := cut_sym_p D ρ N (a.r N) (a.h N) s
  let g (i j : Phase) := fderiv ℝ (fun x : Pos => p (x, i.2) j) i.1
  let H (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
  have Hrows := mthree_drift_rows_lift (G := fun i j => ‖g i j‖) (D := fun i j => ‖H i j‖)
    (E := mthree_spatial_envelope 2 P (a.r N) (a.h N) D.flow.Φ s) (a := a) (μ := vlasovMeasure D.g s)
    hgm.norm hDm.norm (fun i j => norm_nonneg (g i j)) (fun i j => norm_nonneg (H i j)) (mul_nonneg hQ hP) (le_refl (0:ℝ)) hn hr hhpos hg
    hD
    hscaled
  simpa only [Real.rpow_zero,mul_one,P,mul_assoc] using Hrows

end RieszChaos.ProofsB

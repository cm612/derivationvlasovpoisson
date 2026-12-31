module
public import RieszChaos.ProofsB.Cut.MixShiftN5Parts
public import RieszChaos.ProofsB.Cut.MixShiftSpatialRows
public import RieszChaos.ProofsB.Cut.MixJetDrift
public import RieszChaos.ProofsB.M3.DriftLift

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_N5_drift_closed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hscore : ∀ N, D.a N = velocityScore (D.F N)) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α)
    : cut_mix_shift_part D K sc 0 := by
  apply cut_mix_N5_drift_part D hm hscore hα2 hsc hdα
  intro η hη
  have hj := cut_mix_canonical_field_jet D hm (m := 4) (by omega)
  have hv := cut_mix_canonical_score_jet D hm hscore 3 hη
  obtain ⟨_,_,Hd⟩ := cut_mix_log_jet_growth D hm 1 le_rfl hη
  have hd (N : ℕ) (hn : 2 ≤ N) (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      Differentiable ℝ (Real.log ∘ D.F N t) := (Hd N hn t ht).1.differentiable (by simp)
  obtain ⟨C, hC, hjet⟩ := cut_mix_flow_shell_jets D hm hscore hj hv
  obtain ⟨W, hW, hW1, Q, hQ, hrows⟩ := cut_mix_drift_envelope_rows D hm
    (cut_mix_canonical_measure_preserving D hm)
  obtain ⟨Ch, hCh, Hh⟩ := hsc.h_little
  have hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh hW
  refine ⟨Q*C, by positivity, ?_⟩
  filter_upwards [hsc.positive_lengths, hsc.r_le_h, Hh, hsmall, eventually_ge_atTop (2 : ℕ)]
    with N hp hrh hh hsmall' hN z hz s hs
  have hn : 1 ≤ N := by omega
  let a := sc z
  have hr : 0 < a.r N := (hp z hz).1
  have hhpos : 0 < a.h N := (hp z hz).2.1
  have hh' : a.h N ≤ W := by
    exact (by simpa only [mul_one] using hh z hz : a.h N ≤ Ch * (N : ℝ) ^ (-hsc.delta)).trans hsmall'
  let P := C*(N:ℝ)^η
  have hP : 0 ≤ P := by unfold P; positivity
  have hvel : mthree_velocity_bound D.α D.T (D.F N) D.flow.Φ D.χ P := by
    intro r hr s hs u hu x y
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu.2⟩
    simpa only [mthree_advected,micClamp_of_mem ht,mthree_major] using hjet N hN r hr s hs u hu x y
  obtain ⟨hpd, hpm, hgm, hgc, hDm, hB, hg, hD⟩ :=
    cut_mix_drift_pointwise D hm hn (hd N hN) hP hvel hr (hrh z hz) (hh'.trans hW1) hs
  refine ⟨hpd, hpm, hgm, hgc, hDm, hB, ?_⟩
  let p := micTriDrift D.T (a.h N) (shellSymmetrisedKernel D.α D.χ (a.r N) (D.F N)) D.flow.Φ s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1, v) j) i.2
  let H (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
  have Hrows := mthree_drift_rows_lift (G := fun i j => ‖g i j‖) (D := fun i j => ‖H i j‖)
    (E := mthree_drift_envelope D.α P (a.r N) (a.h N) D.flow.Φ s) (a := a) (μ := vlasovMeasure (D.F N) s)
    hgm.norm hDm.norm (fun i j => norm_nonneg (g i j)) (fun i j => norm_nonneg (H i j)) (mul_nonneg hQ hP) (le_refl (0:ℝ)) hn hr hhpos hg
    (fun i j => (hD i j).trans (mthree_drift_second_le hP hr (hrh z hz) D.flow.Φ i j))
    (hrows N hn P hP a.d (hsc.d_nonneg z hz) (hdα z hz) (a.r N) (a.h N) s hr (hrh z hz) hh' hs)
  simpa only [Real.rpow_zero,mul_one,P,mul_assoc] using Hrows

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_N5_spatial_closed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hscore : ∀ N, D.a N = velocityScore (D.F N)) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α)
    : cut_mix_shift_part D K sc 1 := by
  apply cut_mix_N5_spatial_part D hm hscore hα2 hsc hdα
  intro η hη
  have hj := cut_mix_canonical_field_jet D hm (m := 4) (by omega)
  have hv := cut_mix_canonical_score_jet D hm hscore 3 hη
  obtain ⟨_,_,Hd⟩ := cut_mix_log_jet_growth D hm 1 le_rfl hη
  have hd (N : ℕ) (hn : 2 ≤ N) (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      Differentiable ℝ (Real.log ∘ D.F N t) := (Hd N hn t ht).1.differentiable (by simp)
  obtain ⟨C, hC, hjet⟩ := cut_mix_spatial_actual D hm hscore hj hd hv
  obtain ⟨W, hW, hW1, Q, hQ, hrows⟩ := cut_mix_spatial_envelope_rows D hm
    (cut_mix_canonical_measure_preserving D hm)
  obtain ⟨Ch, hCh, Hh⟩ := hsc.h_little
  have hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh hW
  refine ⟨Q*C, by positivity, ?_⟩
  filter_upwards [hsc.positive_lengths, hsc.r_le_h, Hh, hsmall, eventually_ge_atTop (2 : ℕ)]
    with N hp hrh hh hsmall' hN z hz s hs
  have hn : 1 ≤ N := by omega
  let a := sc z
  have hr : 0 < a.r N := (hp z hz).1
  have hhpos : 0 < a.h N := (hp z hz).2.1
  have hh' : a.h N ≤ W := by
    exact (by simpa only [mul_one] using hh z hz : a.h N ≤ Ch * (N : ℝ) ^ (-hsc.delta)).trans hsmall'
  let P := C*(N:ℝ)^η
  have hP : 0 ≤ P := by unfold P; positivity
  obtain ⟨hpd, hpm, hgm, hgc, hDm, hB, hg, hD⟩ :=
    hjet N hN _ _ _ hr (hrh z hz) (hh'.trans hW1) hs
  refine ⟨hpd, hpm, hgm, hgc, hDm, hB, ?_⟩
  let p := shlP D.T (a.h N) D.α D.χ (a.r N) (D.F N) D.flow.Φ s
  let g (i j : Phase) := fderiv ℝ (fun x : Pos => p (x, i.2) j) i.1
  let H (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
  have Hrows := mthree_drift_rows_lift (G := fun i j => ‖g i j‖) (D := fun i j => ‖H i j‖)
    (E := mthree_spatial_envelope D.α P (a.r N) (a.h N) D.flow.Φ s) (a := a) (μ := vlasovMeasure (D.F N) s)
    hgm.norm hDm.norm (fun i j => norm_nonneg (g i j)) (fun i j => norm_nonneg (H i j)) (mul_nonneg hQ hP) (le_refl (0:ℝ)) hn hr hhpos hg
    hD
    (hrows N hn P hP a.d (hsc.d_nonneg z hz) (hdα z hz) (a.r N) (a.h N) s hr (hrh z hz) hh' hs)
  simpa only [Real.rpow_zero,mul_one,P,mul_assoc] using Hrows

end RieszChaos.ProofsB

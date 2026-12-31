module
public import RieszChaos.ProofsB.Cut.MixShiftL2
public import RieszChaos.ProofsB.Cut.MixShiftN5DriftUniform
public import RieszChaos.ProofsB.Cut.MixShiftN5SpatialUniform
public import RieszChaos.ProofsB.Cut.MixShiftN5Rows
public import RieszChaos.ProofsB.Mid.MidUniformE2N5

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_N5_drift_part (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hscore : ∀ N, D.a N = velocityScore (D.F N)) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
      let p := micTriDrift D.T ((sc z).h N) (shellSymmetrisedKernel D.α D.χ ((sc z).r N) (D.F N)) D.flow.Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure (D.F N) s
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))) :
    cut_mix_shift_part D K sc 0 := by
  apply cut_mix_shift_l1_of_l2 D 0
  · obtain ⟨C,hC,H⟩ := hrows 1 zero_lt_one
    filter_upwards [H,mid_physical_scales_eventually hsc,eventually_ge_atTop (1:ℕ)] with N hg hscale hn z hz s hs
    obtain ⟨_,hpm,hgm,_,_,⟨P,Q,B,hP,hQ,hB,hpb,hgb,hBb⟩,_,_,_⟩ := hg z hz s hs
    exact cut_mix_shift_drift_fixed D hm hn (hscale z hz) hs hpm hP (fun i j=>by simpa only [Real.norm_eq_abs] using hpb i j)
  · intro η hη
    obtain ⟨C,hC,H⟩ := cut_mix_N5_drift_uniform D hm hscore hα2 hsc hdα hrows η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,hsc.positive_lengths] with N h hp z hz s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hp z hz
    have hbudget := mid_N5_budget_le (sc z) N hr hh hB hL he hc hν
    have H' := h z hz s hs
    have hV := funext (mid_E2_drift_eval (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s)
    rw [hV]
    exact H'.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_N5_spatial_part (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hscore : ∀ N, D.a N = velocityScore (D.F N)) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
      let p := shlP D.T ((sc z).h N) D.α D.χ ((sc z).r N) (D.F N) D.flow.Φ s
      let g (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure (D.F N) s
      (∀ v : Pos,∀ j : Phase,Differentiable ℝ (fun x : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))) :
    cut_mix_shift_part D K sc 1 := by
  apply cut_mix_shift_l1_of_l2 D 1
  · obtain ⟨C,hC,H⟩ := hrows 1 zero_lt_one
    filter_upwards [H,mid_physical_scales_eventually hsc,eventually_ge_atTop (1:ℕ)] with N hg hscale hn z hz s hs
    obtain ⟨_,hpm,hgm,_,_,⟨P,Q,B,hP,hQ,hB,hpb,hgb,hBb⟩,_,_,_⟩ := hg z hz s hs
    exact cut_mix_shift_spatial_fixed D hm hn (hscale z hz) hs hgm hQ hgb
  · intro η hη
    obtain ⟨C,hC,H⟩ := cut_mix_N5_spatial_uniform D hm hscore hα2 hsc hdα hrows η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,hsc.positive_lengths] with N h hp z hz s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hp z hz
    have hbudget := mid_N5_budget_le (sc z) N hr hh hB hL he hc hν
    have H' := h z hz s hs
    have hV := funext (mid_E2_spatial_eval (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s)
    rw [hV]
    simp only [midRawL2,neg_pow_two] at *
    exact H'.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))

end RieszChaos.ProofsB

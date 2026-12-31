module
public import RieszChaos.ProofsB.Cut.SymShiftL2
public import RieszChaos.ProofsB.Cut.SymN5UniformSpatial
public import RieszChaos.ProofsB.Cut.SymN5UniformDrift

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology Interval InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_uniform_E2_drift (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ)
    {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d ≤ 2-2)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 Lw.T,
      let p := micTriDrift Lw.T ((sc z).h N) (cut_sym_Q Lw ρ N ((sc z).r N)) Lw.flow.Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure Lw.g s
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) Lw.T,
      let V := cut_sym_part Lw ρ (N:=N) (sc z) s 0
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw Lw.g s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  apply cut_sym_part_l1_of_l2 Lw ρ hsy hfix 0
  · obtain ⟨C,hC,H⟩ := hrows 1 zero_lt_one
    filter_upwards [H,mid_physical_scales_eventually hsc] with N hg hscale z hz s hs
    obtain ⟨_,hpm,hgm,_,_,⟨P,Q,B,hP,hQ,hB,hpb,hgb,hBb⟩,_,_,_⟩ := hg z hz s hs
    exact cut_sym_E2_drift_fixed Lw ρ hsy hfix (hscale z hz) hs hpm hP (fun i j=>by simpa only [Real.norm_eq_abs] using hpb i j)
  · intro η hη
    obtain ⟨C,hC,H⟩ := cut_sym_uniform_N5_drift_actual Lw ρ hsy hfix hsc hdα hrows η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,hsc.positive_lengths] with N h hp z hz s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hp z hz
    have hbudget := mid_N5_budget_le (sc z) N hr hh hB hL he hc hν
    have H' := h z hz s hs
    have hV := funext (cut_sym_E2_drift_eval (N:=N) Lw ρ (sc z) s)
    rw [hV]
    exact H'.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_uniform_E2_spatial (Lw : CutTrial) (ρ : ℕ → ℝ) (hsy : cut_sym_data Lw ρ)
    (hfix : cut_sym_fixed Lw ρ)
    {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d ≤ 2-2)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 Lw.T,
      let p := cut_sym_p Lw ρ N ((sc z).r N) ((sc z).h N) s
      let g (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure Lw.g s
      (∀ v : Pos,∀ j : Phase,Differentiable ℝ (fun x : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) Lw.T,
      let V := cut_sym_part Lw ρ (N:=N) (sc z) s 1
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw Lw.g s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hα2 : (2:ℝ) ≤ 2 := le_rfl
  have hb := hsy.base
  have hframe := hsy.frame
  have hχ := Lw.hχ
  apply cut_sym_part_l1_of_l2 Lw ρ hsy hfix 1
  · obtain ⟨C,hC,H⟩ := hrows 1 zero_lt_one
    filter_upwards [H,mid_physical_scales_eventually hsc] with N hg hscale z hz s hs
    obtain ⟨_,hpm,hgm,_,_,⟨P,Q,B,hP,hQ,hB,hpb,hgb,hBb⟩,_,_,_⟩ := hg z hz s hs
    exact cut_sym_E2_spatial_fixed Lw ρ hsy hfix (hscale z hz) hs hgm hQ hgb
  · intro η hη
    obtain ⟨C,hC,H⟩ := cut_sym_uniform_N5_spatial_actual Lw ρ hsy hfix hsc hdα hrows η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,hsc.positive_lengths] with N h hp z hz s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hp z hz
    have hbudget := mid_N5_budget_le (sc z) N hr hh hB hL he hc hν
    have H' := h z hz s hs
    have hV := funext (cut_sym_E2_spatial_eval (N:=N) Lw ρ (sc z) s)
    rw [hV]
    simp only [midRawL2,neg_pow_two] at *
    exact H'.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))

end RieszChaos.ProofsB

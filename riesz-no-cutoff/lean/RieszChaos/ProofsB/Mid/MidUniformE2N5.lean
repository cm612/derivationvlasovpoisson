module
public import RieszChaos.ProofsB.Mid.MidUniformN5DriftActual
public import RieszChaos.ProofsB.Mid.MidUniformN5SpatialActual
public import RieszChaos.ProofsB.Mid.MidE2N5Facts
public import RieszChaos.ProofsB.Mid.MidPartL2Conversion
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
/-- The N5 budget is a nonnegative sub-sum of the exact residual scale. -/
theorem mid_N5_budget_le (sc : MidScales) (N : ℕ) (hr : 0<sc.r N)
    (hh : 0<sc.h N) (hB : 0<sc.B N) (hL : 0<sc.L N) (he : 0<sc.e N) (hc : 0<sc.c N) (hν : 0<sc.nu N) :
    abs (midU sc N+(sc.L N/sc.h N)*midG sc N*sc.B N^(1+sc.d)) ≤ abs (midRawResidualScale sc N) := by
  have hU : 0 ≤ midU sc N := by simp only [midU,midG,midC2,midM2,midM1,midD]; positivity
  have hG : 0 ≤ (sc.L N/sc.h N)*midG sc N*sc.B N^(1+sc.d) := by unfold midG; positivity
  rw [abs_of_nonneg (add_nonneg hU hG)]
  refine le_trans ?_ (le_abs_self _)
  unfold midRawResidualScale mid2First
  have hrest : 0 ≤ sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d+sc.r N^sc.d+Real.sqrt (sc.h N)*sc.r N^sc.d+
    mid1First sc N+mid1Second sc N+(N:ℝ)*sc.e N^(1+sc.d)*midM1 sc N*(midC2 sc N/Real.sqrt (N:ℝ)+midX sc N)+
    mid2Second sc N+mid3 sc N+midD sc N*sc.B N^sc.d+sc.r N^sc.d*sc.L N^2*sc.B N^sc.d+midC1 sc N*midM1 sc N := by
    simp only [mid1First,mid1Second,mid2Second,mid3,midM1,midM2,midD,midG,midC1,midC2,midX,midKappa]
    positivity
  linarith
/-- Uniform extended first norm of physical E2 part 0; all quantitative
primitive rows remain exactly the displayed M3 inputs. -/
theorem mid_uniform_E2_drift {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α  ≤  2) (hdα : ∀ z∈K,(sc z).d  ≤  2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 T,
      let p := micTriDrift T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s 0
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  apply mid_part_l1_of_l2 hb.toBaseProfile hframe 0
  · obtain ⟨C,hC,H⟩ := hrows 1 zero_lt_one
    filter_upwards [H,mid_physical_scales_eventually hsc] with N hg hscale z hz s hs
    obtain ⟨_,hpm,hgm,_,_,⟨P,Q,B,hP,hQ,hB,hpb,hgb,hBb⟩,_,_,_⟩ := hg z hz s hs
    exact mid_E2_drift_fixed hb.toBaseProfile hframe hχ (hscale z hz) hs hpm hP (fun i j=>by simpa only [Real.norm_eq_abs] using hpb i j)
  · intro η hη
    obtain ⟨C,hC,H⟩ := mid_uniform_N5_drift_actual hsc hα hα2 hdα hb hframe hχ hrows η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,hsc.positive_lengths] with N h hp z hz s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hp z hz
    have hbudget := mid_N5_budget_le (sc z) N hr hh hB hL he hc hν
    have H' := h z hz s hs
    have hV := funext (mid_E2_drift_eval (N:=N) α T f Φ χ (sc z) s)
    rw [hV]
    exact H'.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
/-- Uniform extended first norm of physical E2 part 1; all quantitative
primitive rows remain exactly the displayed M3 inputs. -/
theorem mid_uniform_E2_spatial {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α  ≤  2) (hdα : ∀ z∈K,(sc z).d  ≤  2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 T,
      let p := shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s
      let g (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ v : Pos,∀ j : Phase,Differentiable ℝ (fun x : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s 1
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  apply mid_part_l1_of_l2 hb.toBaseProfile hframe 1
  · obtain ⟨C,hC,H⟩ := hrows 1 zero_lt_one
    filter_upwards [H,mid_physical_scales_eventually hsc] with N hg hscale z hz s hs
    obtain ⟨_,hpm,hgm,_,_,⟨P,Q,B,hP,hQ,hB,hpb,hgb,hBb⟩,_,_,_⟩ := hg z hz s hs
    exact mid_E2_spatial_fixed hα hb.toBaseProfile hframe hχ (hscale z hz) hs hgm hQ hgb
  · intro η hη
    obtain ⟨C,hC,H⟩ := mid_uniform_N5_spatial_actual hsc hα hα2 hdα hb hframe hχ hrows η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,hsc.positive_lengths] with N h hp z hz s hs
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hp z hz
    have hbudget := mid_N5_budget_le (sc z) N hr hh hB hL he hc hν
    have H' := h z hz s hs
    have hV := funext (mid_E2_spatial_eval (N:=N) α T f Φ χ (sc z) s)
    rw [hV]
    simp only [midRawL2,neg_pow_two] at *
    exact H'.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
end RieszChaos.ProofsB

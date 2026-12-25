module

public import RieszChaos.ProofsB.ECM1WeakChainDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB.M6

/-! ### Continuity of real interval integrals with moving endpoints -/

/-- Continuity of a dominated indicator integral over `Ioc (c y) (d y)`. -/
lemma ecs_continuousAt_indicator {Y E : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {c d : Y → ℝ} {g : Y → ℝ → E} {y₀ : Y}
    (hc : ContinuousAt c y₀) (hd : ContinuousAt d y₀)
    (hmeas : ∀ y, Measurable (g y))
    (hcont : ∀ r, ContinuousAt (fun y => g y r) y₀)
    {R C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᶠ y in 𝓝 y₀, c y ∈ Icc (-R) R ∧ d y ∈ Icc (-R) R ∧
      ∀ r ∈ Icc (-R) R, ‖g y r‖ ≤ C) :
    ContinuousAt (fun y => ∫ r, (Ioc (c y) (d y)).indicator (g y) r) y₀ := by
  have hbnd : Integrable ((Icc (-R) R).indicator (fun _ : ℝ => C)) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  apply continuousAt_of_dominated (bound := (Icc (-R) R).indicator (fun _ : ℝ => C))
  · filter_upwards [hbd] with y _
    exact ((hmeas y).indicator measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [hbd] with y hy
    obtain ⟨hc', hd', hg⟩ := hy
    filter_upwards with r
    by_cases hr : r ∈ Ioc (c y) (d y)
    · rw [indicator_of_mem hr]
      have hrI : r ∈ Icc (-R) R := ⟨by linarith [hc'.1, hr.1], by linarith [hd'.2, hr.2]⟩
      rw [indicator_of_mem hrI]
      exact hg r hrI
    · rw [indicator_of_notMem hr, norm_zero]
      exact indicator_nonneg (fun _ _ => hC) r
  · exact hbnd
  · have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ c y₀ := by
      rw [ae_iff]; simp
    have h2 : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ d y₀ := by
      rw [ae_iff]; simp
    filter_upwards [h1, h2] with r hr1 hr2
    by_cases hr : r ∈ Ioc (c y₀) (d y₀)
    · obtain ⟨hcr, hrd⟩ := hr
      have hrd' : r < d y₀ := lt_of_le_of_ne hrd hr2
      have e1 : ∀ᶠ y in 𝓝 y₀, c y < r := hc.eventually (gt_mem_nhds hcr)
      have e2 : ∀ᶠ y in 𝓝 y₀, r < d y := hd.eventually (lt_mem_nhds hrd')
      have hev : (fun y => g y r) =ᶠ[𝓝 y₀]
          (fun y => (Ioc (c y) (d y)).indicator (g y) r) := by
        filter_upwards [e1, e2] with y h1 h2
        exact (indicator_of_mem (show r ∈ Ioc (c y) (d y) from ⟨h1, h2.le⟩) _).symm
      exact (hcont r).congr hev
    · have hev : (fun _ : Y => (0 : E)) =ᶠ[𝓝 y₀]
          (fun y => (Ioc (c y) (d y)).indicator (g y) r) := by
        rcases lt_or_gt_of_ne hr1 with h | h
        · have e1 : ∀ᶠ y in 𝓝 y₀, r < c y := hc.eventually (lt_mem_nhds h)
          filter_upwards [e1] with y hy
          refine (indicator_of_notMem ?_ _).symm
          intro hm
          exact absurd hm.1 (not_lt.2 hy.le)
        · have hd0 : d y₀ < r := lt_of_not_ge (fun h' => hr ⟨h, h'⟩)
          have e2 : ∀ᶠ y in 𝓝 y₀, d y < r := hd.eventually (gt_mem_nhds hd0)
          filter_upwards [e2] with y hy
          refine (indicator_of_notMem ?_ _).symm
          intro hm
          exact absurd hm.2 (not_le.2 hy)
      exact continuousAt_const.congr hev

/-- Eventual membership of a continuous real function in a centred interval. -/
lemma ecs_eventually_Icc {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {y₀ : Y}
    (hf : ContinuousAt f y₀) {R : ℝ} (hR : |f y₀| < R) :
    ∀ᶠ y in 𝓝 y₀, f y ∈ Icc (-R) R := by
  have h1 : Icc (-R) R ∈ 𝓝 (f y₀) :=
    Icc_mem_nhds (by linarith [neg_abs_le (f y₀)]) (by linarith [le_abs_self (f y₀)])
  exact hf.eventually_mem h1

/-- Continuity of an interval integral with moving endpoints and integrand depending
on a parameter (dominated, continuous in the parameter for each variable). -/
lemma ecs_continuousAt_var_interval {Y E : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : Y → ℝ} {g : Y → ℝ → E} {y₀ : Y}
    (ha : ContinuousAt a y₀) (hb : ContinuousAt b y₀)
    (hmeas : ∀ y, Measurable (g y))
    (hcont : ∀ r, ContinuousAt (fun y => g y r) y₀)
    {R C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᶠ y in 𝓝 y₀, a y ∈ Icc (-R) R ∧ b y ∈ Icc (-R) R ∧
      ∀ r ∈ Icc (-R) R, ‖g y r‖ ≤ C) :
    ContinuousAt (fun y => ∫ r in a y..b y, g y r) y₀ := by
  have e : (fun y => ∫ r in a y..b y, g y r) = fun y =>
      (∫ r, (Ioc (a y) (b y)).indicator (g y) r) - ∫ r, (Ioc (b y) (a y)).indicator (g y) r := by
    funext y
    exact wk_intervalIntegral_eq_integral_indicator_sub (g y) (a y) (b y)
  rw [e]
  have hbd' : ∀ᶠ y in 𝓝 y₀, b y ∈ Icc (-R) R ∧ a y ∈ Icc (-R) R ∧
      ∀ r ∈ Icc (-R) R, ‖g y r‖ ≤ C := by
    filter_upwards [hbd] with y hy
    exact ⟨hy.2.1, hy.1, hy.2.2⟩
  exact (ecs_continuousAt_indicator ha hb hmeas hcont hC hbd).sub
    (ecs_continuousAt_indicator hb ha hmeas hcont hC hbd')

/-! ### The phase-integrated inner kernel -/

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- For fixed terminal argument `r`, `(s,x) ↦ ∫ₛ^r kpBd r r' x dr'` is continuous. -/
lemma ecs_kpBd_inner_cont (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (r : ℝ)
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {s : Y → ℝ} {x : Y → Phase × Phase} {y₀ : Y}
    (hs : ContinuousAt s y₀) (hx : ContinuousAt x y₀) :
    ContinuousAt (fun y => ∫ r' in s y..r, kpBd hK Tx r r' (x y)) y₀ := by
  set R : ℝ := |s y₀| + |r| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR0
  have hmeas_r' : ∀ y, Measurable (fun r' => kpBd hK Tx r r' (x y)) := by
    intro y
    have hm := kpBd_measurable_joint hK hTc hM
    have hcont' : Continuous fun r' : ℝ => ((r, r'), x y) :=
      ((continuous_const (y := r)).prodMk continuous_id).prodMk continuous_const
    simpa only [Function.comp_apply] using wk_meas_comp hm hcont'.measurable
  have hcont_r' : ∀ r', ContinuousAt (fun y => kpBd hK Tx r r' (x y)) y₀ := by
    intro r'
    exact ((kpBd_cont_fixed hK hTc hM r r').continuousAt).comp hx
  refine ecs_continuousAt_var_interval (g := fun y r' => kpBd hK Tx r r' (x y))
    (a := s) (b := fun _ => r) hs continuousAt_const hmeas_r' hcont_r'
    (R := R) (C := Cb) hCb0 ?_
  have hsR : ∀ᶠ y in 𝓝 y₀, s y ∈ Icc (-R) R := by
    refine ecs_eventually_Icc hs ?_
    rw [hRdef]; linarith [abs_nonneg r]
  have hr_abs : |r| ≤ R := by rw [hRdef]; linarith [abs_nonneg (s y₀)]
  filter_upwards [hsR] with y hy
  refine ⟨hy, abs_le.1 hr_abs, ?_⟩
  intro r' hr'
  exact hCb r r' hr_abs (abs_le.2 hr') (x y)

end RieszChaos.ProofsB.EcS

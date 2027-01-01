module
public import VPFPChaos.Tracking.L.TruncatedCoulombKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Block L: truncated-Coulomb convergence of potentials

Using the truncation and uniform small-ball estimates of `TruncatedCoulombKernel.lean`, this
file proves that convergence of the truncated Coulomb integrals, or equivalently weak
convergence against bounded continuous test functions, implies convergence of the full
Coulomb potentials when the measures have uniformly bounded densities.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Distance bound.** Two finite measures with densities at most `M` have Coulomb
integrals differing by at most the difference of their truncated integrals plus twice the
uniform small-ball bound. -/
theorem trkL_kernel_integral_dist_le
    {ρs ρ0 : Pos → ℝ} (hρs_meas : Measurable ρs) (hρ0_meas : Measurable ρ0)
    {M : ℝ} (hM : 0 ≤ M) (hρs_le : ∀ y, ρs y ≤ M) (hρ0_le : ∀ y, ρ0 y ≤ M)
    (hfin_s : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρs y))))
    (hfin0 : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρ0 y))))
    (x : Pos) {r : ℝ} (hr0 : 0 < r) :
    ‖∫ y, kC (x - y) ∂(volume.withDensity (fun y => ENNReal.ofReal (ρs y)))
       - ∫ y, kC (x - y) ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))‖
      ≤ ‖∫ y, trkL_cutoffKernel x r y
              ∂(volume.withDensity (fun y => ENNReal.ofReal (ρs y)))
         - ∫ y, trkL_cutoffKernel x r y
              ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))‖
        + 2 * (M * (8 * Real.pi * r)) := by
  letI : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρs y))) := hfin_s
  letI : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρ0 y))) := hfin0
  set μs : Measure Pos := volume.withDensity (fun y => ENNReal.ofReal (ρs y)) with hμs
  set μ0 : Measure Pos := volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)) with hμ0
  have hkC_s := trkL_kernel_integrable_of_density hρs_meas hM hρs_le hfin_s x
  have hkC_0 := trkL_kernel_integrable_of_density hρ0_meas hM hρ0_le hfin0 x
  have hcut_s : Integrable (fun y : Pos => trkL_cutoffKernel x r y) μs :=
    Integrable.of_bound (trkL_cutoffKernel_continuous hr0).aestronglyMeasurable
      (4 / r ^ 2) (Filter.Eventually.of_forall fun y => trkL_cutoffKernel_norm_le_const hr0 y)
  have hcut_0 : Integrable (fun y : Pos => trkL_cutoffKernel x r y) μ0 :=
    Integrable.of_bound (trkL_cutoffKernel_continuous hr0).aestronglyMeasurable
      (4 / r ^ 2) (Filter.Eventually.of_forall fun y => trkL_cutoffKernel_norm_le_const hr0 y)
  have hrem_s : Integrable (fun y : Pos => kC (x - y) - trkL_cutoffKernel x r y) μs :=
    hkC_s.sub hcut_s
  have hrem_0 : Integrable (fun y : Pos => kC (x - y) - trkL_cutoffKernel x r y) μ0 :=
    hkC_0.sub hcut_0
  have hadd_s : ∫ y, kC (x - y) ∂μs
      = ∫ y, trkL_cutoffKernel x r y ∂μs
        + ∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μs := by
    rw [← integral_add hcut_s hrem_s]
    congr 1
    funext y
    abel
  have hadd_0 : ∫ y, kC (x - y) ∂μ0
      = ∫ y, trkL_cutoffKernel x r y ∂μ0
        + ∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ0 := by
    rw [← integral_add hcut_0 hrem_0]
    congr 1
    funext y
    abel
  have hrem_bound_s := trkL_kC_sub_cutoffKernel_integral_norm_le hρs_meas hM hρs_le x hr0
  have hrem_bound_0 := trkL_kC_sub_cutoffKernel_integral_norm_le hρ0_meas hM hρ0_le x hr0
  calc ‖∫ y, kC (x - y) ∂μs - ∫ y, kC (x - y) ∂μ0‖
      = ‖(∫ y, trkL_cutoffKernel x r y ∂μs
            - ∫ y, trkL_cutoffKernel x r y ∂μ0)
          + (∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μs
            - ∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ0)‖ := by
        congr 1
        rw [hadd_s, hadd_0]
        abel
    _ ≤ ‖∫ y, trkL_cutoffKernel x r y ∂μs
            - ∫ y, trkL_cutoffKernel x r y ∂μ0‖
          + ‖∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μs
            - ∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ0‖ :=
        norm_add_le _ _
    _ ≤ ‖∫ y, trkL_cutoffKernel x r y ∂μs
            - ∫ y, trkL_cutoffKernel x r y ∂μ0‖
          + (M * (8 * Real.pi * r) + M * (8 * Real.pi * r)) := by
        have h2 : ‖∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μs
            - ∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ0‖
            ≤ M * (8 * Real.pi * r) + M * (8 * Real.pi * r) := by
          calc ‖∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μs
                - ∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ0‖
              ≤ ‖∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μs‖
                + ‖∫ y, (kC (x - y) - trkL_cutoffKernel x r y) ∂μ0‖ :=
                norm_sub_le _ _
            _ ≤ M * (8 * Real.pi * r) + M * (8 * Real.pi * r) :=
                add_le_add hrem_bound_s hrem_bound_0
        exact add_le_add (le_refl _) h2
    _ = ‖∫ y, trkL_cutoffKernel x r y ∂μs
            - ∫ y, trkL_cutoffKernel x r y ∂μ0‖
          + 2 * (M * (8 * Real.pi * r)) := by ring

/-- **Truncated-Coulomb convergence.** If a family of finite measures has uniformly bounded
densities `≤ M` and their truncated Coulomb integrals converge, then the full Coulomb
integrals converge. -/
theorem trkL_kernel_integral_tendsto_of_density
    {α : Type*} {l : Filter α}
    {μs : α → Measure Pos} {μ0 : Measure Pos}
    {ρs : α → Pos → ℝ} {ρ0 : Pos → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hρs_meas : ∀ᶠ a in l, Measurable (ρs a))
    (hρs_le : ∀ᶠ a in l, ∀ y, ρs a y ≤ M)
    (hμs : ∀ᶠ a in l, μs a = volume.withDensity (fun y => ENNReal.ofReal (ρs a y)))
    (hρ0_meas : Measurable ρ0) (hρ0_le : ∀ y, ρ0 y ≤ M)
    (hμ0 : μ0 = volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))
    (hfin : ∀ᶠ a in l, IsFiniteMeasure (μs a)) (hfin0 : IsFiniteMeasure μ0)
    (x : Pos)
    (htrunc : ∀ r : ℝ, 0 < r → Tendsto
      (fun a => ∫ y, trkL_cutoffKernel x r y ∂μs a) l
      (𝓝 (∫ y, trkL_cutoffKernel x r y ∂μ0))) :
    Tendsto (fun a => ∫ y, kC (x - y) ∂μs a) l
      (𝓝 (∫ y, kC (x - y) ∂μ0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C0 : ℝ := M * (8 * Real.pi)
  have hC0nonneg : 0 ≤ C0 := by
    dsimp [C0]
    positivity
  let r : ℝ := ε / (8 * (C0 + 1))
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  have h2C : 2 * C0 * r < ε / 2 := by
    dsimp [r]
    have hden : 0 < 8 * (C0 + 1) := by positivity
    have heq : 2 * C0 * (ε / (8 * (C0 + 1))) = (C0 / (C0 + 1)) * (ε / 4) := by
      field_simp [hden.ne']
      ring
    rw [heq]
    have hratio : C0 / (C0 + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hratio_nonneg : 0 ≤ C0 / (C0 + 1) := by positivity
    nlinarith
  have htr := (Metric.tendsto_nhds.mp (htrunc r hrpos)) (ε / 2) (by linarith)
  filter_upwards [htr, hρs_meas, hρs_le, hμs, hfin] with a ha hmeas hle hmu hfin_a
  have hfin_s' : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρs a y))) := by
    rw [← hmu]
    exact hfin_a
  have hfin0' : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρ0 y))) := by
    rw [← hμ0]
    exact hfin0
  have hdist := trkL_kernel_integral_dist_le (ρs := ρs a) (ρ0 := ρ0)
    hmeas hρ0_meas hM hle hρ0_le hfin_s' hfin0' x hrpos
  have hrewrite : ‖∫ y, kC (x - y) ∂μs a - ∫ y, kC (x - y) ∂μ0‖
      = ‖∫ y, kC (x - y) ∂(volume.withDensity (fun y => ENNReal.ofReal (ρs a y)))
         - ∫ y, kC (x - y) ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))‖ := by
    rw [hmu, hμ0]
  have htrunc_norm : ‖(∫ y, trkL_cutoffKernel x r y ∂μs a)
      - ∫ y, trkL_cutoffKernel x r y ∂μ0‖ < ε / 2 := by
    simpa [dist_eq_norm] using ha
  have hrewrite_trunc :
      ‖∫ y, trkL_cutoffKernel x r y
              ∂(volume.withDensity (fun y => ENNReal.ofReal (ρs a y)))
         - ∫ y, trkL_cutoffKernel x r y
              ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))‖
        = ‖(∫ y, trkL_cutoffKernel x r y ∂μs a)
            - ∫ y, trkL_cutoffKernel x r y ∂μ0‖ := by
    rw [hmu, hμ0]
  have htwo : 2 * (M * (8 * Real.pi * r)) < ε / 2 := by
    have : 2 * (M * (8 * Real.pi * r)) = 2 * C0 * r := by
      dsimp [C0]
      ring
    rw [this]
    exact h2C
  rw [dist_eq_norm]
  calc ‖∫ y, kC (x - y) ∂μs a - ∫ y, kC (x - y) ∂μ0‖
      = ‖∫ y, kC (x - y) ∂(volume.withDensity (fun y => ENNReal.ofReal (ρs a y)))
         - ∫ y, kC (x - y) ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))‖ :=
        hrewrite
    _ ≤ ‖∫ y, trkL_cutoffKernel x r y
              ∂(volume.withDensity (fun y => ENNReal.ofReal (ρs a y)))
         - ∫ y, trkL_cutoffKernel x r y
              ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))‖
          + 2 * (M * (8 * Real.pi * r)) := hdist
    _ = ‖(∫ y, trkL_cutoffKernel x r y ∂μs a)
            - ∫ y, trkL_cutoffKernel x r y ∂μ0‖
          + 2 * (M * (8 * Real.pi * r)) := by rw [hrewrite_trunc]
    _ < ε / 2 + ε / 2 := add_lt_add htrunc_norm htwo
    _ = ε := by ring

/-- **Truncated-Coulomb convergence from weak convergence of bounded continuous test
functions.** -/
theorem trkL_kernel_integral_tendsto_of_weak
    {α : Type*} {l : Filter α}
    {μs : α → Measure Pos} {μ0 : Measure Pos}
    {ρs : α → Pos → ℝ} {ρ0 : Pos → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hρs_meas : ∀ᶠ a in l, Measurable (ρs a))
    (hρs_le : ∀ᶠ a in l, ∀ y, ρs a y ≤ M)
    (hμs : ∀ᶠ a in l, μs a = volume.withDensity (fun y => ENNReal.ofReal (ρs a y)))
    (hρ0_meas : Measurable ρ0) (hρ0_le : ∀ y, ρ0 y ≤ M)
    (hμ0 : μ0 = volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)))
    (hfin : ∀ᶠ a in l, IsFiniteMeasure (μs a)) (hfin0 : IsFiniteMeasure μ0)
    (x : Pos)
    (hweak : ∀ g : Pos → Pos, Continuous g →
      (∃ B : ℝ, ∀ y : Pos, ‖g y‖ ≤ B) →
      Tendsto (fun a => ∫ y, g y ∂μs a) l (𝓝 (∫ y, g y ∂μ0))) :
    Tendsto (fun a => ∫ y, kC (x - y) ∂μs a) l
      (𝓝 (∫ y, kC (x - y) ∂μ0)) := by
  refine trkL_kernel_integral_tendsto_of_density hM hρs_meas hρs_le hμs
    hρ0_meas hρ0_le hμ0 hfin hfin0 x ?_
  intro r hr
  exact hweak (fun y : Pos => trkL_cutoffKernel x r y)
    (trkL_cutoffKernel_continuous hr)
    ⟨4 / r ^ 2, fun y => trkL_cutoffKernel_norm_le_const hr y⟩

end VPFPChaos.Tracking

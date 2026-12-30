module

public import RieszChaos.Infra.SecondChaos
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- Isonormal coordinates vary continuously in measure with their Hilbert-space directions. -/
theorem varSup_cylinder_continuity {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {x : ℕ → H} {y : H}
    (hx : Tendsto x atTop (𝓝 y)) :
    TendstoInMeasure μ (fun n => W (x n)) atTop (W y) := by
  have hnorm (a b : H) : ‖coordLp hW a - coordLp hW b‖ = ‖a-b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real, coordLp_inner,
      ← real_inner_self_eq_norm_sq (coordLp hW a), ← real_inner_self_eq_norm_sq (coordLp hW b),
      coordLp_inner, coordLp_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have heq (n : ℕ) : eLpNorm (W (x n) - W y) 2 μ = ENNReal.ofReal ‖x n - y‖ := by
    have ha := coeFn_coordLp hW (x n)
    have hb := coeFn_coordLp hW y
    have hdiff := (Lp.coeFn_sub (coordLp hW (x n)) (coordLp hW y)).trans (ha.sub hb)
    rw [← eLpNorm_congr_ae hdiff, ← hnorm, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  simp_rw [heq]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
    (tendsto_iff_norm_sub_tendsto_zero.mp hx)

/-- A sequence of converging directions admits a subsequence whose
isonormal coordinates converge almost everywhere. -/
theorem varSup_cylinder_ae {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {x : ℕ → H} {y : H}
    (hx : Tendsto x atTop (𝓝 y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ,
      Tendsto (fun n => W (x (φ n)) z) atTop (𝓝 (W y z)) :=
  (varSup_cylinder_continuity hW hx).exists_seq_tendsto_ae

end RieszChaos.ProofsB

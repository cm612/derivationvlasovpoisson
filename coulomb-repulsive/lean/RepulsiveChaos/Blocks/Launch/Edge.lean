module
public import RepulsiveChaos.Blocks.Defs
public import RepulsiveChaos.Infra.Product.P3

/-! Launch edges (blueprint BLOCKS-PROOFS, LG1): the one-particle mass of a launch box is at most
`C H³ W⁶`, since the density is bounded and the box is a product of two balls. Upstream of
`Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- The launch box around `z₀` with position radius `r₁` and velocity radius `r₂`. -/
theorem launchBox_eq (z₀ : Phase) (r₁ r₂ : ℝ) :
    {z : Phase | ‖z.1-z₀.1‖ ≤ r₁ ∧ ‖z.2-z₀.2‖ ≤ r₂} =
      Metric.closedBall z₀.1 r₁ ×ˢ Metric.closedBall z₀.2 r₂ := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_prod, Metric.mem_closedBall, dist_eq_norm]

/-- (LG1) Edge probability: the single-mark law has bounded density, so the launch box has mass
`≤ C H³ W⁶`. -/
theorem launch_edge_probability (δ T pad Cdata cdata : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ z₀ : Phase,
        (∫⁻ z in {z : Phase | ‖z.1-z₀.1‖ ≤ 100*blockH N*bumpW δ N ∧ ‖z.2-z₀.2‖ ≤ 100*bumpW δ N},
          ENNReal.ofReal (f t z)) ≤ ENNReal.ofReal (C*(blockH N)^3*(bumpW δ N)^6) := by
  set V : ℝ := (volume (Metric.closedBall (0:Pos) 1)).toReal with hVdef
  have hVpos : 0 < V := by
    apply ENNReal.toReal_pos
    · exact (Metric.measure_closedBall_pos volume (0:Pos) one_pos).ne'
    · exact measure_closedBall_lt_top.ne
  have hVeq : volume (Metric.closedBall (0:Pos) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  refine ⟨(|Cdata|+1) * V^2 * 10^12, by positivity, ?_⟩
  intro f hf N hN t ht z₀
  have hK : ∀ z, f t z ≤ |Cdata|+1 := by
    intro z
    have hb := (repulsive_density_bounds hf (paddedWindow_of_Icc hf.pad_pos ht)).2.1 z
    have hexp : Real.exp (-(cdata*‖z.2‖)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hf.c_pos.le (norm_nonneg _)))
    have h1 : Cdata * Real.exp (-(cdata*‖z.2‖)) ≤ Cdata := mul_le_of_le_one_right hf.C_pos.le hexp
    have h2 : Cdata ≤ |Cdata|+1 := by linarith [le_abs_self Cdata]
    linarith [hb.2]
  have hK0 : 0 ≤ |Cdata|+1 := by positivity
  have hH : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hW : 0 ≤ bumpW δ N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr1 : 0 ≤ 100*blockH N*bumpW δ N := mul_nonneg (mul_nonneg (by norm_num) hH) hW
  have hr2 : 0 ≤ 100*bumpW δ N := mul_nonneg (by norm_num) hW
  rw [launchBox_eq z₀ (100*blockH N*bumpW δ N) (100*bumpW δ N)]
  have hBm : MeasurableSet (Metric.closedBall z₀.1 (100*blockH N*bumpW δ N) ×ˢ
      Metric.closedBall z₀.2 (100*bumpW δ N)) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  calc (∫⁻ z in Metric.closedBall z₀.1 (100*blockH N*bumpW δ N) ×ˢ
          Metric.closedBall z₀.2 (100*bumpW δ N), ENNReal.ofReal (f t z))
      ≤ ∫⁻ _ in Metric.closedBall z₀.1 (100*blockH N*bumpW δ N) ×ˢ
          Metric.closedBall z₀.2 (100*bumpW δ N), ENNReal.ofReal (|Cdata|+1) :=
        setLIntegral_mono' hBm (fun z _ => ENNReal.ofReal_le_ofReal (hK z))
    _ = ENNReal.ofReal (|Cdata|+1) * volume (Metric.closedBall z₀.1 (100*blockH N*bumpW δ N) ×ˢ
          Metric.closedBall z₀.2 (100*bumpW δ N)) := setLIntegral_const _ _
    _ = ENNReal.ofReal (|Cdata|+1) * (ENNReal.ofReal ((100*blockH N*bumpW δ N)^3) * ENNReal.ofReal V *
          (ENNReal.ofReal ((100*bumpW δ N)^3) * ENNReal.ofReal V)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_closedBall' volume z₀.1 hr1,
          Measure.addHaar_closedBall' volume z₀.2 hr2, finrank_euclideanSpace_fin, hVeq]
    _ = ENNReal.ofReal ((|Cdata|+1) * V^2 * 10^12 * (blockH N)^3 * (bumpW δ N)^6) := by
        have e : ∀ x y : ℝ, 0 ≤ x → ENNReal.ofReal x * ENNReal.ofReal y = ENNReal.ofReal (x*y) :=
          fun x y hx => (ENNReal.ofReal_mul hx).symm
        have hA3 : (0:ℝ) ≤ (100*blockH N*bumpW δ N)^3 := pow_nonneg hr1 3
        have hB3 : (0:ℝ) ≤ (100*bumpW δ N)^3 := pow_nonneg hr2 3
        rw [e _ _ hB3, e _ _ hA3, e _ _ (mul_nonneg hA3 hVpos.le), e _ _ hK0]
        congr 1
        ring

end RepulsiveChaos

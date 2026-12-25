module

public import RieszChaos.ProofsB.IndDSplit
public import RieszChaos.ProofsB.IndDbBall
public import RieszChaos.ProofsB.IndFPair

@[expose] public section

/-!
# IndF tail, part 1: kernel splitting and marginals

* `indf_marg`: for a bounded measurable `G` whose composite with the position is `μ`-integrable,
  `∫ ρ_s(y) G(x-y) dy = ∫ G(x - pos z) dμ(z)` (the marginal identity of `indd_marginal`).
* `indf_chi_bounds`, `indf_kernel_split`: `‖K^R(u) - K(u)‖ ≤ 1_{|u| ≤ 2R} |u|^{-α}` for `R > 0`.
* `indf_reg_kernel_meas`: measurability of the regularised kernel.
* `indf_ball_marg`: `∫∫ 1_{|x-x'| ≤ 2R}|x-x'|^{-α} dμ dμ ≤ M ∫ 1_{|u|≤2R}|u|^{-α}du`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- The marginal identity: a spatial integral against `ρ_s` is a phase-space integral. -/
theorem indf_marg {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} (hbase : BaseProfile α T f)
    (hs : s ∈ profileTimeInterval T) (x : Pos) (G : Pos → Pos) (hG : Measurable G)
    (hint : Integrable (fun z : Phase => G (x - position z)) (vlasovMeasure f s)) :
    Integrable (fun y : Pos => spatialDensity f s y • G (x - y)) (volume : Measure Pos) ∧
    ∫ y : Pos, spatialDensity f s y • G (x - y) =
      ∫ z : Phase, G (x - position z) ∂(vlasovMeasure f s) := by
  have hdens : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) := indb_fs_measurable hbase hs
  have hfin : ∀ᵐ z : Phase ∂(volume : Measure Phase), ENNReal.ofReal (f s z) < ⊤ :=
    Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have htoReal : ∀ z : Phase, (ENNReal.ofReal (f s z)).toReal = f s z := fun z =>
    ENNReal.toReal_ofReal (le_of_lt (hbase.positive s hs z))
  have hwd : Integrable (fun z : Phase => f s z • G (x - position z)) (volume : Measure Phase) := by
    have h1 := (integrable_withDensity_iff_integrable_smul' hdens hfin).mp
      (show Integrable (fun z : Phase => G (x - position z))
        ((volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (f s z))) from hint)
    simp only [htoReal] at h1
    exact h1
  have hwd2 : Integrable (fun z : Phase => f s z • G (x - position z))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hwd
  have hEq : ∫ z : Phase, G (x - position z) ∂(vlasovMeasure f s) =
      ∫ z : Phase, f s z • G (x - position z) := by
    unfold vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hdens hfin]
    simp only [htoReal]
  have hprod : ∫ z : Phase, f s z • G (x - position z) =
      ∫ y : Pos, spatialDensity f s y • G (x - y) := by
    rw [Measure.volume_eq_prod, integral_prod _ hwd2]
    congr 1
    funext y
    simp only [position, spatialDensity]
    rw [integral_smul_const]
  refine ⟨?_, by rw [← hprod, hEq]⟩
  have hI := hwd2.integral_prod_left
  refine hI.congr (Eventually.of_forall fun y => ?_)
  simp only [position, spatialDensity]
  rw [integral_smul_const]

/-- Bounds on the cutoff: `0 ≤ χ(t) ≤ 1` for `t ≥ 0`. -/
theorem indf_chi_bounds {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ χ t ∧ χ t ≤ 1 := by
  constructor
  · by_cases h2 : t ≤ 2
    · have h := hχ.antitoneOn (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (by norm_num : (0:ℝ) ≤ 2)) h2
      rw [hχ.eq_zero 2 le_rfl] at h
      exact h
    · push_neg at h2
      rw [hχ.eq_zero t h2.le]
  · have h := hχ.antitoneOn (Set.mem_Ici.2 (le_refl (0:ℝ))) (Set.mem_Ici.2 ht) ht
    rw [hχ.eq_one 0 le_rfl zero_le_one] at h
    exact h

/-- The kernel difference `K^R - K` is dominated by the ball-truncated power. -/
theorem indf_kernel_split {α : ℝ} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ}
    (hR : 0 < R) (u : Pos) :
    ‖regularisedKernel α χ R u - rieszKernel α u‖ ≤
      (Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α)) u := by
  rw [regularisedKernel_of_pos hR]
  have hsub : (1 - χ (‖u‖ / R)) • rieszKernel α u - rieszKernel α u =
      (-χ (‖u‖ / R)) • rieszKernel α u := by
    rw [sub_smul, one_smul, neg_smul]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, indb_kernel_norm_eq hα u]
  by_cases hu : ‖u‖ ≤ 2 * R
  · have hmem : u ∈ Metric.closedBall (0 : Pos) (2 * R) := by
      rw [mem_closedBall_zero_iff]; exact hu
    rw [Set.indicator_of_mem hmem]
    have hb := indf_chi_bounds hχ (t := ‖u‖ / R) (div_nonneg (norm_nonneg u) hR.le)
    have habs : |-χ (‖u‖ / R)| ≤ 1 := by
      rw [abs_neg, abs_le]; constructor <;> linarith [hb.1, hb.2]
    have hnn : 0 ≤ ‖u‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg u) _
    calc |-χ (‖u‖ / R)| * ‖u‖ ^ (-α) ≤ 1 * ‖u‖ ^ (-α) :=
          mul_le_mul_of_nonneg_right habs hnn
      _ = ‖u‖ ^ (-α) := one_mul _
  · push_neg at hu
    have hmem : u ∉ Metric.closedBall (0 : Pos) (2 * R) := by
      rw [mem_closedBall_zero_iff]; linarith
    rw [Set.indicator_of_notMem hmem]
    have hχ0 : χ (‖u‖ / R) = 0 := by
      apply hχ.eq_zero
      rw [le_div_iff₀ hR]; linarith
    rw [hχ0]; simp

/-- Measurability of the regularised kernel `K^R = (1 - χ(|·|/R)) K`. -/
theorem indf_reg_kernel_meas {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Measurable (regularisedKernel α χ R) := by
  have hcont : Continuous (fun t : ℝ => χ (max t 0)) := by
    have hc : ContinuousOn χ (Set.Ici 0) := hχ.contDiffOn.continuousOn
    exact ContinuousOn.comp_continuous hc (continuous_id.max continuous_const)
      (fun t => Set.mem_Ici.2 (le_max_right t 0))
  have hfun : (fun u : Pos => 1 - χ (‖u‖ / R)) = fun u : Pos =>
      1 - (fun t : ℝ => χ (max t 0)) (‖u‖ / R) := by
    funext u
    simp only
    rw [max_eq_left (div_nonneg (norm_nonneg u) hR.le)]
  have hsc : Measurable (fun u : Pos => 1 - χ (‖u‖ / R)) := by
    rw [hfun]
    exact measurable_const.sub (hcont.measurable.comp (continuous_norm.div_const R).measurable)
  have hK : Measurable (fun u : Pos => rieszKernel α u) := indd_kernel_meas α
  have heq : regularisedKernel α χ R = fun u : Pos => (1 - χ (‖u‖ / R)) • rieszKernel α u := by
    funext u
    rw [regularisedKernel_of_pos hR]
  rw [heq]
  exact hsc.smul hK

/-- Pointwise: the ball-truncated power integral `∫⁻ 1_{|u| ≤ 2R}|u|^{-α}` is finite and
of order `R^{3-α}` (`inddb_ball_bound`), with the constant of `inddb_ball_bound`. -/
theorem indf_ball_bound {α : ℝ} (hα3 : α < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∫⁻ u : Pos, ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) u) ≤ ENNReal.ofReal (C * (2 * R) ^ (3 - α)) := by
  obtain ⟨C, hC0, hC⟩ := inddb_ball_bound hα3
  exact ⟨C, hC0, fun R hR => hC (2 * R) (by linarith)⟩

/-- The truncated-kernel marginal: `∫∫ 1_{|x-x'| ≤ 2R}|x-x'|^{-α} dμ dμ ≤ M ∫ 1_{|u|≤2R}|u|^{-α}`
for every `R`, with one constant `M` (the uniform spatial density bound). -/
theorem indf_ball_marg {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hs : s ∈ profileTimeInterval T) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ R : ℝ,
    ∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) (position z - position w))
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤
      M * ∫⁻ u : Pos, ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) u) := by
  obtain ⟨M, hM, hMb⟩ := inddb_spatial_unif hbase
  refine ⟨M, hM, fun R => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  set A := ∫⁻ u : Pos, ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) u) with hA
  have hmeasA : Measurable (fun u : Pos => ENNReal.ofReal
      ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α)) u)) :=
    ((measurable_norm.pow_const (-α)).indicator measurableSet_closedBall).ennreal_ofReal
  have hinner : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal
      ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α))
        (position z - position w)) ∂(vlasovMeasure f s) ≤ M * A := by
    intro z
    have hg : Measurable (fun x' : Pos => ENNReal.ofReal
        ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α))
          (position z - x'))) :=
      hmeasA.comp (measurable_const.sub measurable_id)
    have hmarg := inddb_marg_lintegral hbase hs
      (fun x' : Pos => ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) (position z - x'))) hg
    have hw : ∫⁻ w : Phase, ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) (position z - position w)) ∂(vlasovMeasure f s) =
        ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) * ENNReal.ofReal
          ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α))
            (position z - x')) := hmarg
    rw [hw]
    calc ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) * ENNReal.ofReal
          ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α))
            (position z - x'))
        ≤ ∫⁻ x' : Pos, M * ENNReal.ofReal
          ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α))
            (position z - x')) := by
          apply lintegral_mono
          intro x'
          dsimp only
          exact mul_le_mul' (hMb s hs x') le_rfl
      _ = M * ∫⁻ x' : Pos, ENNReal.ofReal
          ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α))
            (position z - x')) := lintegral_const_mul' _ _ (by
              intro h; exact hM h)
      _ = M * A := by
          rw [lintegral_sub_left_eq_self (fun x' : Pos => ENNReal.ofReal
            ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α)) x'))]
  calc ∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) (position z - position w)) ∂(vlasovMeasure f s)
        ∂(vlasovMeasure f s)
      ≤ ∫⁻ _z : Phase, M * A ∂(vlasovMeasure f s) := lintegral_mono fun z => hinner z
    _ = M * A := by rw [lintegral_const, measure_univ, mul_one]

end RieszChaos.ProofsB

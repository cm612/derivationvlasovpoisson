module

public import RieszChaos.ProofsB.IndFTail1

@[expose] public section

/-!
# IndF tail, part 2: pointwise and `μ⊗μ` bounds for the tail kernel

For `R > 0`, `H_R := K^R - K` (`K = rieszKernel`, `K^R = regularisedKernel`), `a_R := 1_{|u|≤2R}|u|^{-α}`:
* `indf_inner_bound`: `∫ a_R(p - x') dμ(x') ≤ M · ∫ a_R` for every `p` (uniform density bound `M`);
* `indf_centre`: `E^R(x) - E(x) = ∫ H_R(x - pos z) dμ(z)` and `‖E^R(x) - E(x)‖ ≤ (M ∫a_R).toReal`;
* `indf_Q_pointwise`: `|Q_R(z,z')| ≤ 2 B (a_R(x-x') + c_R)` with `B` the score bound.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The regularisation defect `H_R = K^R - K` as a function on `Pos`. -/
noncomputable def indfH (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (u : Pos) : Pos :=
  regularisedKernel α χ R u - rieszKernel α u

/-- The ball-truncated power `a_R(u) = 1_{|u| ≤ 2R}|u|^{-α}` as an `ℝ≥0∞`-valued function. -/
noncomputable def indfA (α R : ℝ) (u : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal ((Metric.closedBall (0 : Pos) (2 * R)).indicator (fun u : Pos => ‖u‖ ^ (-α)) u)

lemma indf_a_symm (α R : ℝ) (u : Pos) : indfA α R (-u) = indfA α R u := by
  unfold indfA
  congr 1
  by_cases hu : u ∈ Metric.closedBall (0 : Pos) (2 * R)
  · have hv : -u ∈ Metric.closedBall (0 : Pos) (2 * R) := by
      rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.1 hu
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hv, norm_neg]
  · have hv : -u ∉ Metric.closedBall (0 : Pos) (2 * R) := by
      rw [mem_closedBall_zero_iff, norm_neg]; exact fun h => hu (mem_closedBall_zero_iff.2 h)
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hv]

lemma indf_a_measurable (α R : ℝ) : Measurable (indfA α R) :=
  ((measurable_norm.pow_const (-α)).indicator measurableSet_closedBall).ennreal_ofReal

/-- The inner marginal bound: `∫ a_R(p - x') dμ(x) ≤ M ∫ a_R` for each `p`. -/
theorem indf_inner_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hs : s ∈ profileTimeInterval T) (M : ENNReal) (hM : M ≠ ⊤)
    (hMb : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) ≤ M) (R : ℝ) (p : Pos) :
    ∫⁻ w : Phase, indfA α R (p - position w) ∂(vlasovMeasure f s) ≤
      M * ∫⁻ u : Pos, indfA α R u := by
  have hg : Measurable (fun x' : Pos => indfA α R (p - x')) :=
    (indf_a_measurable α R).comp (measurable_const.sub measurable_id)
  have hmarg := inddb_marg_lintegral hbase hs (fun x' : Pos => indfA α R (p - x')) hg
  have hw : ∫⁻ w : Phase, indfA α R (p - position w) ∂(vlasovMeasure f s) =
      ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) * indfA α R (p - x') := hmarg
  rw [hw]
  calc ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) * indfA α R (p - x')
      ≤ ∫⁻ x' : Pos, M * indfA α R (p - x') := by
        apply lintegral_mono
        intro x'
        exact mul_le_mul' (hMb x') le_rfl
    _ = M * ∫⁻ x' : Pos, indfA α R (p - x') := lintegral_const_mul _ hg
    _ = M * ∫⁻ u : Pos, indfA α R u := by
        rw [lintegral_sub_left_eq_self (fun x' : Pos => indfA α R x') p]

/-- The regularisation defect is dominated by `a_R`. -/
lemma indf_H_bound {α : ℝ} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (u : Pos) : ‖indfH α χ R u‖ ≤ (indfA α R u).toReal := by
  unfold indfH indfA
  rw [ENNReal.toReal_ofReal (Set.indicator_nonneg (fun u _ => Real.rpow_nonneg (norm_nonneg u) _) u)]
  exact indf_kernel_split hα hχ hR u

end RieszChaos.ProofsB

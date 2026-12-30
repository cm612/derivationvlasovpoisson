module

public import RieszChaos.ProofsB.ZeroSub.ZsbScoreSupport
public import RieszChaos.ProofsB.ZeroSub.ZsbRegMix
public import RieszChaos.ProofsB.ZeroSub.ZsbRemove

/-! # Fixed-radius kernel convergence along a trajectory from the positive support -/
@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T R : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}

theorem zsb_eta_zero : Tendsto zovEta atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall zovEta_nonneg) ?_ zsb_eta_small
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_mul_of_one_le_left (zovEta_nonneg n) (by exact_mod_cast hn)

theorem zsb_row_limit (hα : IsRieszExponent α) (hf : FlatProfile α T f) (g : Phase → ℝ)
    (t : ℝ) (z : Phase) :
    Tendsto (fun n => zsbF hα hf g n t z) atTop (𝓝 (f t z)) := by
  simpa only [zsbF, zlgF, sub_zero, one_mul, zero_mul, add_zero] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub zsb_eta_zero).mul_const (f t z)).add
      (zsb_eta_zero.mul_const (zlgG hα hf g t z))

theorem zsb_reg_positive (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (z w : Phase) (hz : 0 < f 0 z) :
    TendstoUniformlyOn
      (fun n t => regularisedPulledBackKernel α χ R (zsbF hα hf g n) Φ t z w)
      (fun t => regularisedPulledBackKernel α χ R f Φ t z w)
      atTop (profileTimeInterval T) := by
  obtain ⟨A,B,hA,hB,h⟩ := zsb_score_support hα hf hg hΦ z hz
  have H := zsb_family hα hf hg
  let C := 2 * R^(-α)
  have hC : 0 ≤ C := by unfold C; positivity
  have hl : Tendsto (fun n => zovEta n * ((B+A)*C)) atTop (𝓝 0) := by
    simpa only [zero_mul] using zsb_eta_zero.mul_const ((B+A)*C)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hl.eventually_lt_const hε, eventually_ge_atTop 1] with N hεN hN t ht
  let x := Φ t 0 z
  let y := Φ t 0 w
  let G := zsbF hα hf g N
  let P := velocityScore G t x
  let Q := velocityScore f t x
  let U := regularisedForceKernel α χ R G t x y
  let V := regularisedForceKernel α χ R f t x y
  have hu : ‖U‖ ≤ C := zsb_reg_force hα hχ hR (H.prob N t ht) (H.meas N t ht) x y
  have huv : ‖U - V‖ ≤ zovEta N * C := zsb_reg_force_diff hα hχ hR hf hg N ht x y
  have hd : inner ℝ P U - inner ℝ Q V =
      inner ℝ (P-Q) U + inner ℝ Q (U-V) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  change dist (inner ℝ Q V) (inner ℝ P U) < ε
  rw [dist_comm, Real.dist_eq, hd]
  calc _ ≤ |inner ℝ (P-Q) U| + |inner ℝ Q (U-V)| := abs_add_le _ _
    _ ≤ (zovEta N * B) * C + A * (zovEta N * C) :=
      add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((h t ht).2 N hN) hu (norm_nonneg _) (mul_nonneg (zovEta_nonneg _) hB)))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (h t ht).1 huv (norm_nonneg _) hA))
    _ = zovEta N * ((B+A)*C) := by ring
    _ < ε := hεN

#print axioms zsb_eta_zero
#print axioms zsb_row_limit
#print axioms zsb_reg_positive

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.AsmResidual

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped BigOperators

/-- The affine taper has magnitude at most one on the integration
interval, including both endpoints. -/
theorem cut_asm_taper_bounds {h u : ℝ} (hh : 0 < h) (hu : u ∈ Icc 0 h) :
    0 ≤ 1 - u / h ∧ 1 - u / h ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one hh).2 hu.2), sub_le_self _ (div_nonneg hu.1 hh.le)⟩

set_option maxHeartbeats 500000 in
/-- The first norm of a tapered pair statistic is bounded by the sum
of its offset-integrated absolute means. This applies directly to the
transport-cost and switch-cost pieces of the derivative. -/
theorem cut_asm_taper_l1 {N : ℕ} {h : ℝ} (hh : 0 < h) {μ : Measure (Config N)}
    [SFinite μ] (Q : Fin N → Fin N → ℝ → Config N → ℝ)
    (hq : ∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (Q i j)) ((volume.restrict (Ioc 0 h)).prod μ)) :
    (∫ Z, |(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in (0 : ℝ)..h, (1-u/h) * Q i j u Z| ∂μ) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in (0 : ℝ)..h, ∫ Z, |Q i j u Z| ∂μ := by
  classical
  let ν : Measure ℝ := volume.restrict (Ioc 0 h)
  simp_rw [intervalIntegral.integral_of_le hh.le]
  let P (i j : Fin N) (Z : Config N) := ∫ u, (1-u/h) * Q i j u Z ∂ν
  let R (i j : Fin N) (Z : Config N) := ∫ u, |Q i j u Z| ∂ν
  have hT : ∀ᵐ u ∂ν, 0 ≤ 1-u/h ∧ 1-u/h ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      cut_asm_taper_bounds hh ⟨hu.1.le,hu.2⟩
  have hQ (i j : Fin N) (hij : i < j) :
      Integrable (Function.uncurry (fun (Z : Config N) u => Q i j u Z)) (μ.prod ν) :=
    (hq i j hij).swap
  have hW (i j : Fin N) (hij : i < j) :
      Integrable (Function.uncurry (fun (Z : Config N) u => (1-u/h) * Q i j u Z)) (μ.prod ν) := by
    have hm : AEStronglyMeasurable (fun q : Config N × ℝ => 1-q.2/h) (μ.prod ν) :=
      (measurable_const.sub (measurable_snd.div_const _)).aestronglyMeasurable
    have hW' : ∀ᵐ q : Config N × ℝ ∂(μ.prod ν), ‖1-q.2/h‖ ≤ (1:ℝ) := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).tendsto_ae.eventually hT] with q hq
      simpa only [Real.norm_eq_abs, abs_of_nonneg hq.1] using hq.2
    exact (hQ i j hij).bdd_mul hm hW'
  have hP (i j : Fin N) (hij : i < j) : Integrable (P i j) μ :=
    (hW i j hij).integral_prod_left
  have hR (i j : Fin N) (hij : i < j) : Integrable (R i j) μ :=
    (hQ i j hij).abs.integral_prod_left
  have hPR (i j : Fin N) (hij : i < j) : ∀ᵐ Z ∂μ, |P i j Z| ≤ R i j Z := by
    filter_upwards [(hQ i j hij).prod_right_ae, (hW i j hij).prod_right_ae] with Z hqZ hWZ
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hWZ.norm hqZ.abs ?_)
    filter_upwards [hT] with u hu
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  let I (i : Fin N) := Finset.univ.filter (i < ·)
  have hSum (i : Fin N) : Integrable (fun Z => ∑ j ∈ I i, P i j Z) μ :=
    integrable_finsetSum _ fun j hj => hP i j (Finset.mem_filter.mp hj).2
  have hRSum (i : Fin N) : Integrable (fun Z => ∑ j ∈ I i, R i j Z) μ :=
    integrable_finsetSum _ fun j hj => hR i j (Finset.mem_filter.mp hj).2
  have hv (i : Fin N) : ∀ᵐ Z ∂μ, ∑ j ∈ I i, |P i j Z| ≤ ∑ j ∈ I i, R i j Z := by
    have hall := (I i).eventually_all.mpr (fun j hj => hPR i j (Finset.mem_filter.mp hj).2)
    exact hall.mono fun _ h => Finset.sum_le_sum h
  have hw : ∀ᵐ Z ∂μ, ∀ i : Fin N, ∑ j ∈ I i, |P i j Z| ≤ ∑ j ∈ I i, R i j Z :=
    ae_all_iff.mpr hv
  have hN : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hPt : Integrable (fun Z => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, P i j Z) μ :=
    (integrable_finsetSum _ fun i _ => hSum i).const_mul _
  have hRt : Integrable (fun Z => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, R i j Z) μ :=
    (integrable_finsetSum _ fun i _ => hRSum i).const_mul _
  change (∫ Z, |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, P i j Z| ∂μ) ≤ _
  calc
    _ ≤ ∫ Z, (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, R i j Z ∂μ := by
      refine integral_mono_ae hPt.abs hRt ?_
      filter_upwards [hw] with Z hZ
      rw [abs_mul, abs_of_nonneg hN]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hN
      exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (hZ i)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hRSum i)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j hj => hR i j (Finset.mem_filter.mp hj).2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact integral_integral_swap (hQ i j (Finset.mem_filter.mp hj).2).abs

end RieszChaos.ProofsB

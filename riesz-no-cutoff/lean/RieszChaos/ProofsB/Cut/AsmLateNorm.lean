module

public import RieszChaos.ProofsB.Cut.AsmNorm

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped BigOperators

/-- The first norm of an offset-integrated pair sum is bounded by the
pairwise absolute means on any common late-offset interval. -/
theorem cut_asm_late_l1 {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    {μ : Measure (Config N)} [SFinite μ]
    (Q : Fin N → Fin N → ℝ → Config N → ℝ)
    (hq : ∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (Q i j)) ((volume.restrict (Ioc a b)).prod μ)) :
    (∫ Z, |(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in a..b, Q i j u Z| ∂μ) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in a..b, ∫ Z, |Q i j u Z| ∂μ := by
  classical
  let ν := volume.restrict (Ioc a b)
  simp_rw [intervalIntegral.integral_of_le hab]
  let P (i j : Fin N) (Z : Config N) := ∫ u, Q i j u Z ∂ν
  let R (i j : Fin N) (Z : Config N) := ∫ u, |Q i j u Z| ∂ν
  have hP (i j : Fin N) (hij : i < j) : Integrable (P i j) μ :=
    (hq i j hij).integral_prod_right
  have hR (i j : Fin N) (hij : i < j) : Integrable (R i j) μ :=
    (hq i j hij).abs.integral_prod_right
  have hPR (i j : Fin N) (Z : Config N) : |P i j Z| ≤ R i j Z := by
    simpa only [P,R,Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => Q i j u Z) (μ := ν)
  let I (i : Fin N) := Finset.univ.filter (i < ·)
  have hPSum (i : Fin N) : Integrable (fun Z => ∑ j ∈ I i, P i j Z) μ :=
    integrable_finsetSum _ fun j hj => hP i j (Finset.mem_filter.mp hj).2
  have hRSum (i : Fin N) : Integrable (fun Z => ∑ j ∈ I i, R i j Z) μ :=
    integrable_finsetSum _ fun j hj => hR i j (Finset.mem_filter.mp hj).2
  have hPt : Integrable (fun Z => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, P i j Z) μ :=
    (integrable_finsetSum _ fun i _ => hPSum i).const_mul _
  have hRt : Integrable (fun Z => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, R i j Z) μ :=
    (integrable_finsetSum _ fun i _ => hRSum i).const_mul _
  change (∫ Z, |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, P i j Z| ∂μ) ≤ _
  calc
    _ ≤ ∫ Z, (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ I i, R i j Z ∂μ :=
      integral_mono hPt.abs hRt fun Z => by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hPR i j Z)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hRSum i)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j hj => hR i j (Finset.mem_filter.mp hj).2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact integral_integral_swap (hq i j (Finset.mem_filter.mp hj).2).abs.swap

end RieszChaos.ProofsB

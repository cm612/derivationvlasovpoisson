module

public import Mathlib.Probability.Moments.Variance

@[expose] public section
namespace ChaosF.S7
open MeasureTheory ProbabilityTheory

/-- Independent source centering costs only the sum of the individual
second moments. The scalar version can be applied coordinatewise to
the two components of a forward impulse. -/
theorem signed_centered_variance_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (X : ι → α → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) :
    ∫ Z : ι → α, (∑ i, (X i (Z i)-∫ z, X i z ∂μ))^2 ∂(Measure.pi fun _ : ι => μ) ≤
      ∑ i, ∫ z, (X i z)^2 ∂μ := by
  classical
  let ν := Measure.pi fun _ : ι => μ
  let c := fun i => ∫ z, X i z ∂μ
  let Y := fun i z => X i z-c i
  have hm (i : ι) : MemLp (Y i) 2 μ := (hX i).sub (memLp_const _)
  have hi (i : ι) : Integrable (X i) μ := (hX i).integrable (by norm_num)
  have hY (i : ι) : ∫ z, Y i z ∂μ = 0 := by
    unfold Y
    rw [integral_sub (hi i) (integrable_const _)]
    simp [c]
  have hmp (i : ι) := measurePreserving_eval (fun _ : ι => μ) i
  have hiY (i : ι) : Integrable (fun Z : ι → α => Y i (Z i)) ν :=
    ((hm i).comp_measurePreserving (hmp i)).integrable (by norm_num)
  have hcent : ∫ Z : ι → α, ∑ i, Y i (Z i) ∂ν = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hiY i)]
    apply Finset.sum_eq_zero
    intro i _
    have p := integral_map (hmp i).measurable.aemeasurable
      (f:=Y i) (by rw [(hmp i).map_eq]; exact (hm i).aestronglyMeasurable)
    rw [(hmp i).map_eq,hY] at p
    exact p.symm
  have hSm : AEMeasurable (fun Z : ι → α => ∑ i, Y i (Z i)) ν :=
    (integrable_finsetSum _ fun i _ => hiY i).aemeasurable
  have hva := variance_sum_pi (μ:=fun _ : ι => μ) hm
  have heq : (∑ i, fun Z : ι → α => Y i (Z i)) = (fun Z : ι → α => ∑ i, Y i (Z i)) := by
    funext Z
    rw [Finset.sum_apply]
  rw [heq] at hva
  change variance (fun Z : ι → α => ∑ i, Y i (Z i)) ν = ∑ i, variance (Y i) μ at hva
  rw [variance_eq_integral hSm,hcent] at hva
  change (∫ Z : ι → α, (∑ i, Y i (Z i))^2 ∂ν) ≤ _
  simp only [sub_zero] at hva
  rw [hva]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold Y
  rw [variance_sub_const (hX i).aestronglyMeasurable,variance_eq_sub (hX i)]
  exact sub_le_self _ (sq_nonneg _)

end ChaosF.S7

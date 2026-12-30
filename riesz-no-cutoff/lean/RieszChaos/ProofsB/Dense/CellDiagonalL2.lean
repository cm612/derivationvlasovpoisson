module

public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.Dense.DiagonalActualBound

/-! # Disjoint cell compression of the diagonal kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Squared kernel entries obey the local Cauchy--Schwarz budget. -/
theorem dense_cell_entry_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a J : Ω→ℝ} (ha : AEMeasurable a μ) (hJ : AEMeasurable J μ) :
    ENNReal.ofReal ((∫ p,a p*J p ∂μ)^2) ≤
      (∫⁻ p,ENNReal.ofReal (a p^2) ∂μ)*(∫⁻ p,ENNReal.ofReal (J p^2) ∂μ) := by
  have habs : ENNReal.ofReal |∫ p,a p*J p ∂μ| ≤
      ∫⁻ p,ENNReal.ofReal (|a p| * |J p|) ∂μ := by
    have H := eNorm_integral_le_lintegral_eNorm (μ:=μ) (fun p=>a p*J p)
    simpa only [Real.eNorm_eq_ofReal_abs,abs_mul] using H
  have h := lintegral_mul_le_sqrt (μ:=μ) (fun p=>abs_nonneg (a p)) (fun p=>abs_nonneg (J p))
    (continuous_abs.measurable.comp_aemeasurable ha) (continuous_abs.measurable.comp_aemeasurable hJ)
  simp only [sq_abs] at h
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have H := pow_le_pow_left' (habs.trans h) 2
  rw [mul_pow, hsq, hsq] at H
  rw [← sq_abs (∫ p,a p*J p ∂μ),ENNReal.ofReal_pow (abs_nonneg _)]
  exact H

/-- Squaring entries on disjoint phase-pair cells pays no number of
cells. The same envelope applies to each tensor bump on its own cell. -/
theorem dense_disjoint_cell_entries {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) {U : Set Ω} (S : ι→Set Ω) (a : ι→Ω→ℝ) (J : Ω→ℝ)
    (hS : ∀ i∈I,MeasurableSet (S i)) (hsub : ∀ i∈I,S i⊆U)
    (hd : Set.PairwiseDisjoint (I : Set ι) S)
    (ha : ∀ i∈I,AEMeasurable (a i) (μ.restrict (S i))) (hJ : Measurable J)
    {B : ℝ≥0∞} (hB : ∀ i∈I,(∫⁻ p in S i,ENNReal.ofReal (a i p^2) ∂μ)≤B) :
    ENNReal.ofReal (∑ i∈I,(∫ p in S i,a i p*J p ∂μ)^2) ≤
      B*(∫⁻ p in U,ENNReal.ofReal (J p^2) ∂μ) := by
  classical
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  calc
    _ ≤ ∑ i∈I,B*(∫⁻ p in S i,ENNReal.ofReal (J p^2) ∂μ) := by
      refine Finset.sum_le_sum fun i hi=>?_
      exact (dense_cell_entry_square (μ.restrict (S i)) (ha i hi) hJ.aemeasurable).trans
        (mul_le_mul' (hB i hi) le_rfl)
    _ = B*(∫⁻ p in ⋃ i∈I,S i,ENNReal.ofReal (J p^2) ∂μ) := by
      rw [lintegral_biUnion_finset hd hS,Finset.mul_sum]
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (iUnion₂_subset hsub))

end RieszChaos.ProofsB

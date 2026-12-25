module

public import ChaosF.Section7.Proofs.SignedCenteredVariance
public import ChaosF.Setting.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Vector second moments for centered independent sources -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory

private theorem arr_weighted_centered_coordinates {α ι : Type} [Fintype ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (X : ι → α → Pos)
    (hX : ∀ i, MemLp (X i) 2 μ) :
    (∫ Z : ι → α, ‖∑ i, (X i (Z i) - ∫ z, X i z ∂μ)‖^2
      ∂(Measure.pi fun _ : ι => μ)) ≤ ∑ i, ∫ z, ‖X i z‖^2 ∂μ := by
  let ν := Measure.pi fun _ : ι => μ
  let c := fun i => ∫ z, X i z ∂μ
  let Y := fun Z : ι → α => ∑ i, (X i (Z i) - c i)
  let p : Fin 3 → Pos →L[ℝ] ℝ := EuclideanSpace.proj
  let S := fun j (Z : ι → α) => ∑ i, (p j (X i (Z i)) - p j (c i))
  have hp (j i) : MemLp (fun z => p j (X i z)) 2 μ :=
    (hX i).continuousLinearMap_comp (p j)
  have hS (j : Fin 3) : MemLp (S j) 2 ν :=
    memLp_finsetSum _ fun i _ =>
      ((hp j i).comp_measurePreserving (measurePreserving_eval _ i)).sub (memLp_const _)
  have hc (j i) : (∫ z, p j (X i z) ∂μ) = p j (c i) :=
    (p j).integral_comp_comm ((hX i).integrable (by norm_num))
  have hnorm (v : Pos) : ‖v‖^2 = ∑ j, (p j v)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [p, Real.norm_eq_abs, sq_abs]
  have hsum (j Z) : p j (Y Z) = S j Z := by simp [Y, S, map_sum]
  have hcoord (j : Fin 3) :
      (∫ Z, (S j Z)^2 ∂ν) ≤ ∑ i, ∫ z, (p j (X i z))^2 ∂μ := by
    have hh := S7.signed_centered_variance_pi μ (fun i z => p j (X i z)) (hp j)
    simp_rw [hc] at hh
    exact hh
  change (∫ Z, ‖Y Z‖^2 ∂ν) ≤ _
  calc
    _ = ∑ j : Fin 3, ∫ Z, (S j Z)^2 ∂ν := by
      simp_rw [hnorm, hsum]
      exact integral_finsetSum _ (fun j _ => (hS j).integrable_sq)
    _ ≤ ∑ j : Fin 3, ∑ i, ∫ z, (p j (X i z))^2 ∂μ :=
      Finset.sum_le_sum fun j _ => hcoord j
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [hnorm]
      exact (integral_finsetSum _ (fun j _ => (hp j i).integrable_sq)).symm

theorem arr_weighted_centered {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (J : Finset (Fin N)) (X : α → Pos)
    (hX : MemLp X 2 μ) :
    (∫ Z : Fin N → α, ‖∑ i ∈ J, (X (Z i) - ∫ z, X z ∂μ)‖^2
      ∂(Measure.pi fun _ : Fin N => μ)) ≤ N * ∫ z, ‖X z‖^2 ∂μ := by
  let A := fun (i : Fin N) z => if i ∈ J then X z else 0
  have hA (i : Fin N) : MemLp (A i) 2 μ := by
    by_cases hi : i ∈ J
    · simpa only [A, hi, ite_true] using hX
    · simpa only [A, hi, ite_false] using (memLp_const (0 : Pos) (μ := μ) (p := 2))
  have hterm (i : Fin N) (Z : Fin N → α) :
      A i (Z i) - (∫ z, A i z ∂μ) =
        if i ∈ J then X (Z i) - (∫ z, X z ∂μ) else 0 := by
    by_cases hi : i ∈ J <;> simp [A, hi]
  have hbound := arr_weighted_centered_coordinates μ A hA
  simp_rw [hterm, ← Finset.sum_filter] at hbound
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ ∑ _i : Fin N, ∫ z, ‖X z‖^2 ∂μ := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ J
      · simp [A, hi]
      · simpa [A, hi] using (integral_nonneg (μ := μ) (fun z => sq_nonneg ‖X z‖))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end ChaosF.Proofs

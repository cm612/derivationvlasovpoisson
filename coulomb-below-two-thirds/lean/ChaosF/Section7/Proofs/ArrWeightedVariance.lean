module

public import ChaosF.Section7.Proofs.ArrWeightedPotential

/-! # Weighted second moments from bounds on pairs of receivers -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory

/-- A second-moment bound obtained by integrating the finite expansion of the square. -/
theorem arr_weighted_variance {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (w : ι → ℝ) (F : ι → Ω → ℝ) (K : ι → ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hI : ∀ i ∈ I, ∀ j ∈ I, Integrable (fun x => F i x * F j x) μ)
    (hK : ∀ i ∈ I, ∀ j ∈ I, (∫ x, F i x * F j x ∂μ) ≤ K i j) :
    (∫ x, (∑ i ∈ I, w i * F i x) ^ 2 ∂μ) ≤
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * K i j := by
  have he (x : Ω) :
      (∑ i ∈ I, w i * F i x) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, (w i * w j) * (F i x * F j x) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      Integrable (fun x => (w i * w j) * (F i x * F j x)) μ :=
    (hI i hi j hj).const_mul _
  simp_rw [he]
  rw [integral_finsetSum I (fun i hi => integrable_finsetSum _ (hint i hi))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_finsetSum I (hint i hi)]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hK i hi j hj) (mul_nonneg (hw i hi) (hw j hj))

/-- Cubic local mass control converts a two-point inverse-distance estimate
into the weighted second moment used in the replacement bound. -/
theorem arr_weighted_variance_potential {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] (μ : Measure Ω)
    {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) (F : Fin n → Ω → ℝ)
    {C W B d : ℝ} (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hB : 0 ≤ B) (hd : 0 < d) (hd₁ : d ≤ 1) (ht : ∑ i, w i ≤ W)
    (h : ∀ a : X, ∀ y ≥ d,
      ∑ i ∈ Finset.univ.filter (fun i => ‖x i - a‖ ≤ y), w i ≤ W * y ^ 3 + B)
    (hI : ∀ i j, Integrable (fun z => F i z * F j z) μ)
    (hK : ∀ i j, (∫ z, F i z * F j z ∂μ) ≤ C / (d + ‖x j - x i‖)) :
    (∫ z, (∑ i, w i * F i z) ^ 2 ∂μ) ≤ 80 * C * W * (W + B / d) := by
  have hW : 0 ≤ W := (Finset.sum_nonneg fun i _ => hw i).trans ht
  have hrow (i : Fin n) :
      ∑ j, w j / (d + ‖x j - x i‖) ≤ 80 * (W + B / d) :=
    arr_weighted_potential w (fun j => ‖x j - x i‖) hw (fun _ => norm_nonneg _)
      hW hB hd hd₁ ht (h (x i))
  calc
    _ ≤ ∑ i, ∑ j, w i * w j * (C / (d + ‖x j - x i‖)) :=
      arr_weighted_variance μ Finset.univ w F _ (fun i _ => hw i)
        (fun i _ j _ => hI i j) (fun i _ j _ => hK i j)
    _ = ∑ i, (C * w i) * ∑ j, w j / (d + ‖x j - x i‖) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, (C * w i) * (80 * (W + B / d)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg hC (hw i))
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      calc
        _ ≤ (C * W) * (80 * (W + B / d)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC)
            (mul_nonneg (by norm_num) (add_nonneg hW (div_nonneg hB hd.le)))
        _ = _ := by ring

end ChaosF.Proofs

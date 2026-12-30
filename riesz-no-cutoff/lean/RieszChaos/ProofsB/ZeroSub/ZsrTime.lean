module

public import RieszChaos.Proofs.KernelP11

/-! # Time derivatives of the composed backward kernel -/
@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace RieszChaos.ProofsB

/-- Differentiating the square of a kernel in a time parameter preserves
the product weight in the two exterior variables. -/
theorem zsr_hasDerivAt_composed {μ : Measure Phase}
    {c d : ℝ → Phase → Phase → ℝ} {w : Phase → ℝ} {s : ℝ} {I : Set ℝ}
    (hI : I ∈ 𝓝 s) (hw : Integrable (fun z => w z ^ 2) μ)
    (hw0 : ∀ z, 0 ≤ w z) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ r ∈ I, ∀ z y, |c r z y| ≤ A * w z * w y)
    (hd : ∀ r ∈ I, ∀ z y, |d r z y| ≤ B * w z * w y)
    (hcm : ∀ r ∈ I, ∀ y, AEStronglyMeasurable (fun z => c r z y) μ)
    (hdm : ∀ y, AEStronglyMeasurable (fun z => d s z y) μ)
    (hder : ∀ r ∈ I, ∀ z y, HasDerivAt (fun q => c q z y) (d r z y) r)
    (z y : Phase) :
    HasDerivAt (fun r => -(c r z y + c r y z + ∫ v, c r v z * c r v y ∂μ))
      (-(d s z y + d s y z + ∫ v, d s v z * c s v y + c s v z * d s v y ∂μ)) s ∧
      |-(d s z y + d s y z + ∫ v, d s v z * c s v y + c s v z * d s v y ∂μ)| ≤
        (2 * B + 2 * A * B * ∫ v, w v ^ 2 ∂μ) * w z * w y := by
  have hs : s ∈ I := mem_of_mem_nhds hI
  let q := 2 * A * B * w z * w y
  have hprod : ∀ r ∈ I, ∀ v,
      ‖d r v z * c r v y + c r v z * d r v y‖ ≤ q * w v ^ 2 := by
    intro r hr v
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    simp only [Real.norm_eq_abs]
    calc
      _ ≤ (B * w v * w z) * (A * w v * w y) + (A * w v * w z) * (B * w v * w y) :=
        add_le_add
          (mul_le_mul (hd r hr v z) (hc r hr v y) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hB (hw0 v)) (hw0 z)))
          (mul_le_mul (hc r hr v z) (hd r hr v y) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hA (hw0 v)) (hw0 z)))
      _ = _ := by dsimp [q]; ring
  have hcs : Integrable (fun v => c s v z * c s v y) μ := by
    refine (hw.const_mul (A ^ 2 * w z * w y)).mono' ((hcm s hs z).mul (hcm s hs y))
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (A * w v * w z) * (A * w v * w y) :=
        mul_le_mul (hc s hs v z) (hc s hs v y) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hA (hw0 v)) (hw0 z))
      _ = _ := by ring
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => c r v z * c r v y)
    (F' := fun r v => d r v z * c r v y + c r v z * d r v y)
    hI ((show ∀ᶠ r in 𝓝 s, r ∈ I from hI).mono fun r hr => (hcm r hr z).mul (hcm r hr y)) hcs
    (((hdm z).mul (hcm s hs y)).add ((hcm s hs z).mul (hdm y)))
    (ae_of_all _ fun v r hr => hprod r hr v) (hw.const_mul q)
    (ae_of_all _ fun v r hr => (hder r hr v z).mul (hder r hr v y))).2
  have hnorm := norm_integral_le_of_norm_le (hw.const_mul q) (ae_of_all _ (hprod s hs))
  rw [integral_const_mul] at hnorm
  refine ⟨(((hder s hs z y).add (hder s hs y z)).add hdiff).neg, ?_⟩
  rw [abs_neg]
  calc
    _ ≤ (|d s z y| + |d s y z|) + ‖∫ v, d s v z * c s v y + c s v z * d s v y ∂μ‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (B * w z * w y + B * w y * w z) + q * ∫ v, w v ^ 2 ∂μ :=
      add_le_add (add_le_add (hd s hs z y) (hd s hs y z)) hnorm
    _ = _ := by dsimp [q]; ring

#print axioms zsr_hasDerivAt_composed

end RieszChaos.ProofsB

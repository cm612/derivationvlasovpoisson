module

public import ChaosF.Section7.Proofs.SignedColourLaw

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Keeping the tuple in the first colour and doubling the contribution
of each outside source in the second colour preserves the conditional
mean. No independence between different tuple placements is asserted. -/
theorem signed_colour_source_mean {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T J : Finset ι) (hTJ : Disjoint T J) (v : ι → E) :
    let μ := signedColourLaw ι
    let A : Set (ι → Bool) := {c | ∀ i∈T, c i = true}
    (∫ c in A, ∑ j ∈ J, if c j = false then (2:ℝ) • v j else 0 ∂μ) =
      ((μ A).toReal : ℝ) • ∑ j ∈ J, v j := by
  classical
  let μ := signedColourLaw ι
  let A : Set (ι → Bool) := {c | ∀ i∈T, c i = true}
  haveI : IsProbabilityMeasure μ := by unfold μ signedColourLaw; infer_instance
  have hmeas (j : ι) : MeasurableSet {c : ι → Bool | c j = false} := by
    change MeasurableSet ((fun c : ι → Bool => c j) ⁻¹' {false})
    exact (measurable_pi_apply j) (measurableSet_singleton false)
  have hcalc (j : ι) (hj : j∈J) :
      (∫ c in A, if c j = false then (2:ℝ) • v j else 0 ∂μ) = (μ A).toReal • v j := by
    have hdis : j∉T := fun hj' => Finset.disjoint_left.mp hTJ hj' hj
    let B : Set (ι → Bool) := {c | c j = false}
    have he : (fun c : ι → Bool => if c j = false then (2:ℝ) • v j else 0) =
        B.indicator (fun _ => (2:ℝ) • v j) := by
      funext c
      by_cases h : c j = false <;> simp [B,h]
    rw [he,setIntegral_indicator (hmeas j),setIntegral_const,show A ∩ B =
      {c : ι → Bool | (∀ i∈T, c i = true) ∧ c j = false} from rfl]
    change ((μ {c | (∀ i∈T, c i = true) ∧ c j = false}).toReal : ℝ) • ((2:ℝ) • v j) = _
    rw [signed_colour_outside T j hdis,ENNReal.toReal_mul,smul_smul]
    have ha : μ {c | ∀ i∈T, c i = true} = μ A := rfl
    rw [ha]
    congr 1
    norm_num
    ring
  change (∫ c in A, ∑ j ∈ J, if c j = false then (2:ℝ) • v j else 0 ∂μ) =
    (μ A).toReal • ∑ j ∈ J, v j
  rw [integral_finsetSum J (fun j _ => Integrable.of_finite),Finset.smul_sum]
  exact Finset.sum_congr rfl hcalc

end ChaosF.S7

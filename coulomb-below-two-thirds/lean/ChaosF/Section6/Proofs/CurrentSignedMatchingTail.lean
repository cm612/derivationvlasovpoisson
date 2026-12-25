module
public import ChaosF.Section6.Proofs.StagedConditional

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6
open scoped ENNReal

/-- The current matching uses frozen shifts, so its variance is the
small displacement-sensitive cap times the sum of the absolute first
moments. The separate, larger cap is used in the Bernstein linear term.
The means use signed cancellation, not the absolute first moment. -/
theorem current_signed_matching_tail {ι : Type*} [Fintype ι] {Ω : ι→Type*}
    [∀ i,MeasurableSpace (Ω i)] (μ : ∀ i,Measure (Ω i))
    [∀ i,IsProbabilityMeasure (μ i)] (Y : ∀ i,Ω i→ℝ)
    (hY : ∀ i,Measurable (Y i)) (b D W : ℝ) (hb : 0<b)
    (hD : 0≤D) (hW : 0≤W)
    (hcap : ∀ i x,|Y i x|≤b)
    (hsmall : ∀ i x,|Y i x|≤D)
    (d m : ι→ℝ)
    (hfirst : ∀ i,(∫ x,|Y i x| ∂(μ i))≤d i)
    (hm : ∀ i,|∫ x,Y i x ∂(μ i)|≤m i)
    (htotal : ∑ i,d i≤W) (t : ℝ) (ht : 0≤t) :
    Measure.pi μ {ω | (∑ i,m i)+Real.sqrt (2*(D*W)*t)+(4/3)*b*t≤
      |∑ i,Y i (ω i)|} ≤ ENNReal.ofReal (2*Real.exp (-t)) := by
  have hv (i : ι) : (∫ x,Y i x^2 ∂(μ i))≤D*d i := by
    have hi : Integrable (Y i) (μ i) := Integrable.of_bound (hY i).aestronglyMeasurable b
      (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using hcap i x)
    have h2 : Integrable (fun x=>Y i x^2) (μ i) :=
      Integrable.of_bound ((hY i).pow_const 2).aestronglyMeasurable (b^2)
        (ae_of_all _ fun x=>by
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcap i x) 2)
    calc
      _ ≤ ∫ x,D*|Y i x| ∂(μ i) :=
        integral_mono h2 (hi.abs.const_mul D) (fun x=>by
          rw [←sq_abs]
          simpa only [pow_two] using mul_le_mul_of_nonneg_right (hsmall i x) (abs_nonneg (Y i x)))
      _ = D*(∫ x,|Y i x| ∂(μ i)) := integral_const_mul _ _
      _ ≤ D*d i := mul_le_mul_of_nonneg_left (hfirst i) hD
  have hvar : ∑ i,∫ x,Y i x^2 ∂(μ i)≤D*W := by
    calc
      _ ≤ ∑ i,D*d i := sum_le_sum fun i _=>hv i
      _ = D*(∑ i,d i) := (mul_sum _ _ _).symm
      _ ≤ D*W := mul_le_mul_of_nonneg_left htotal hD
  exact staged_product_signed μ Y hY b hb hcap m hm (D*W) (mul_nonneg hD hW) hvar t ht

end ChaosF.Proofs

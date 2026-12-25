module

public import RieszChaos.ProofsB.Mid.MidN8Mutual

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Exact Cauchy-Schwarz loss on a measurable exceptional event.
No boundedness is required of the factor multiplying the event. -/
theorem mid_tail_cs {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : X→ℝ) (hF : Integrable (fun x=>F x^2) μ)
    (E : Set X) (hE : MeasurableSet E) {B δ : ℝ} (hB : 0≤B)
    (hF2 : ∫ x,F x^2 ∂μ≤B^2) (hδ : μ.real E≤δ) :
    Integrable (fun x=>E.indicator (fun _=>(1:ℝ)) x*|F x|) μ ∧
      ∫ x,E.indicator (fun _=>(1:ℝ)) x*|F x| ∂μ≤B*Real.sqrt δ := by
  let I := E.indicator (fun _ : X=>(1:ℝ))
  have hIm : Measurable I := measurable_const.indicator hE
  have hI0 (x : X) : 0≤I x := indicator_nonneg (fun _ _=>zero_le_one) _
  have hI1 (x : X) : I x≤1 := by by_cases hx:x∈E <;> simp [I,hx]
  have hIsq : (fun x=>I x^2)=I := by funext x; by_cases hx:x∈E <;> simp [I,hx]
  have hIi : Integrable I μ :=
    (integrable_const (1:ℝ)).mono' hIm.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hI0 x)]; exact hI1 x)
  have hIint : ∫ x,I x ∂μ=μ.real E := by
    unfold I
    rw [integral_indicator_const _ hE]
    simp [Measure.real]
  have hIs : Integrable (fun x=>I x^2) μ := by rw [hIsq]; exact hIi
  have hF' : Integrable (fun x=>|F x|^2) μ := by simp only [sq_abs]; exact hF
  have hFr : Real.sqrt (∫ x,|F x|^2 ∂μ)≤B := by
    simp only [sq_abs]
    exact (Real.sqrt_le_sqrt hF2).trans_eq (Real.sqrt_sq hB)
  have hIr : Real.sqrt (∫ x,I x^2 ∂μ)≤Real.sqrt δ := by
    rw [hIsq,hIint]; exact Real.sqrt_le_sqrt hδ
  obtain ⟨hint,H⟩ := mid_row_product_bound I (fun x=>|F x|) hI0 (fun _=>abs_nonneg _)
    hIs hF' (Real.sqrt_nonneg _) hB hIr hFr
  exact ⟨hint,H.trans_eq (mul_comm _ _)⟩

/-- Markov for absolute second moment, in the exact real probability
form needed for the truncation threshold. -/
theorem mid_tail_second {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : X→ℝ) (hFm : Measurable F) (hFi : Integrable (fun x=>F x^2) μ)
    {lam B : ℝ} (hlam : 0<lam) (hF2 : ∫ x,F x^2 ∂μ≤B^2) :
    μ.real {x | lam < |F x|}≤B^2/lam^2 := by
  let E := {x | lam < |F x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hFm.abs
  let I := E.indicator (fun _ : X=>(1:ℝ))
  have hI : Integrable I μ := (integrable_const (1:ℝ)).mono' (measurable_const.indicator hE).aestronglyMeasurable
    (ae_of_all _ fun x=>by by_cases hx:x∈E <;> simp [I,hx])
  have hIval : ∫ x,I x ∂μ=μ.real E := by unfold I; rw [integral_indicator_const _ hE]; simp [Measure.real]
  have hpt (x : X) : lam^2*I x≤F x^2 := by
    by_cases hx:x∈E
    · have hh : lam < |F x| := hx
      simp only [I,indicator_of_mem hx,mul_one]
      rw [←sq_abs (F x)]; exact pow_le_pow_left₀ hlam.le hh.le 2
    · simp [I,hx,sq_nonneg]
  have H := integral_mono (hI.const_mul (lam^2)) hFi hpt
  rw [integral_const_mul,hIval] at H
  apply (le_div_iff₀ (sq_pos_of_pos hlam)).mpr
  calc _=lam^2*μ.real E := mul_comm _ _
    _≤_ := H.trans hF2

end RieszChaos.ProofsB

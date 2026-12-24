module
public import ThermalChaos.Paths.Force.Resample
public import ThermalChaos.Paths.Force.MeanAssembly

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem variance_replacement_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (hN : 2≤N)
    (f : (Fin N→α)→ℝ) (hf : Measurable f) (hfb : ∃ B,∀ X,|f X|≤B)
    (A : Fin N→(Fin N→α)→ℝ) (hAm : ∀ i,Measurable (A i)) (hA0 : ∀ i X,0≤A i X)
    (L : ℝ) (hL : ∀ i X,|A i X|≤L) (M K : ℝ) (hM : 0<M) (hK : 0<K)
    (hA2 : ∀ i, (∫ X,(A i X)^2 ∂(Measure.pi fun _ : Fin N=>μ))≤M)
    (hrep : ∀ X i y,|f X-f (Function.update X i y)|≤K*q N*(1+A i X+A i (Function.update X i y))) :
    evariance f (Measure.pi fun _ : Fin N=>μ)≤ENNReal.ofReal ((3*K^2*(1+2*M))/N) := by
  let πN := Measure.pi (fun _ : Fin N=>μ)
  letI : IsProbabilityMeasure πN := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>μ)))
  obtain ⟨B,hB⟩ := hfb
  have hq : 0<q N := by unfold q;positivity
  let c := 3*K^2*(q N)^2
  have hc : 0≤c := by unfold c;positivity
  let R := fun i (X : Fin N→α)=>∫ y,(f X-f (Function.update X i y))^2 ∂μ
  have hRow (i : Fin N) : ∫ X,R i X ∂πN ≤ c*(1+2*M) := by
    let T := fun X=> (A i X)^2
    have hTm : Measurable T := (hAm i).pow_const 2
    have hTb (X) : |T X|≤L^2 := by
      unfold T
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hL i X,abs_nonneg (A i X),sq_abs (A i X)]
    have hTI := (bounded_memLp_two πN T hTm _ hTb).integrable (by norm_num)
    let U := fun X : Fin N→α=>∫ y,T (Function.update X i y) ∂μ
    have hUm : Measurable U := (hTm.comp (update_meas N i)).stronglyMeasurable.integral_prod_right'.measurable
    have hUI := (bounded_memLp_two πN U hUm _ (fun X=>bounded_integral μ _ (bounded_section_meas _ (hTm.comp (update_meas N i)) X) _ (fun y=>hTb _))).integrable (by norm_num)
    have hUeq : (∫ X,U X ∂πN)=∫ X,T X ∂πN := integral_update_eq μ N T hTm _ hTb i
    have hRm : Measurable (R i) := (replacement_sq_meas N f hf i).stronglyMeasurable.integral_prod_right'.measurable
    have hRb (X) : |R i X|≤(2*B)^2 :=
      bounded_integral μ _ (bounded_section_meas _ (replacement_sq_meas N f hf i) X) _ (replacement_sq_bound N f B hB i X)
    have hRI := (bounded_memLp_two πN (R i) hRm _ hRb).integrable (by norm_num)
    have hpt (X : Fin N→α) : R i X≤c*(1+T X+U X) := by
      let W := fun y : α=>T (Function.update X i y)
      have hWI := (bounded_memLp_two μ W (bounded_section_meas _ (hTm.comp (update_meas N i)) X) _ (fun y=>hTb _)).integrable (by norm_num)
      have hF := (bounded_memLp_two μ _ (bounded_section_meas _ (replacement_sq_meas N f hf i) X) _ (replacement_sq_bound N f B hB i X)).integrable (by norm_num)
      have hdom : Integrable (fun y=>c*(1+T X+W y)) μ := ((integrable_const _).add hWI).const_mul _
      calc
        _≤∫ y,c*(1+T X+W y) ∂μ := by
          apply integral_mono hF hdom
          intro y
          have hr := hrep X i y
          have hsq : (f X-f (Function.update X i y))^2≤(K*q N*(1+A i X+A i (Function.update X i y)))^2 := by
            nlinarith [abs_nonneg (f X-f (Function.update X i y)),sq_abs (f X-f (Function.update X i y))]
          refine hsq.trans ?_
          unfold c T W
          have hh : (1+A i X+A i (Function.update X i y))^2≤3*(1+(A i X)^2+(A i (Function.update X i y))^2) := by
            nlinarith [sq_nonneg (A i X-1),sq_nonneg (A i (Function.update X i y)-1),sq_nonneg (A i X-A i (Function.update X i y))]
          nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (K*q N))]
        _=_ := by rw [integral_const_mul,integral_add (integrable_const _) hWI,integral_const];simp [W,U]
    have hdom : Integrable (fun X=>c*(1+T X+U X)) πN := (((integrable_const _).add hTI).add hUI).const_mul _
    have h := integral_mono hRI hdom hpt
    have h1T : Integrable (fun X=>1+T X) πN := (integrable_const _).add hTI
    rw [integral_const_mul,integral_add h1T hUI,integral_add (integrable_const _) hTI,integral_const,hUeq] at h
    have hm : (∫ X,T X ∂πN)≤M := hA2 i
    simp at h
    nlinarith [mul_le_mul_of_nonneg_left hm hc]
  apply (efron_stein μ f hf ⟨B,hB⟩).trans
  apply ENNReal.ofReal_le_ofReal
  change (1/2)*(∑ i : Fin N,∫ X,R i X ∂πN)≤_
  have hsum : (∑ i : Fin N,∫ X,R i X ∂πN)≤N*(c*(1+2*M)) := by
    calc
      _≤∑ _i : Fin N,c*(1+2*M) := Finset.sum_le_sum fun i _=>hRow i
      _=_ := by simp
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  calc
    _≤(1/2)*(N*(c*(1+2*M))) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _≤_ := by unfold c q;field_simp; nlinarith

end ThermalChaos.PathsProofs

module
public import ThermalChaos.Stop.Time.InitialCover
public import ThermalChaos.Stop.Shared.Arithmetic
public import ThermalChaos.Partition.Marked

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem initial_restricted_chernoff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f r : α→ℝ) (hf : Measurable f) (hr : Measurable r)
    (c t M : ℝ) (hc : 0<c) (hM : 0≤M)
    (hplus : (∫⁻ x,if r x≤100 then ENNReal.ofReal (Real.exp (c*f x)) else 0 ∂μ)≤ENNReal.ofReal M)
    (hminus : (∫⁻ x,if r x≤100 then ENNReal.ofReal (Real.exp ((-c)*f x)) else 0 ∂μ)≤ENNReal.ofReal M) :
    μ {x|r x≤50 ∧ t< |f x| }≤ENNReal.ofReal (2*M*Real.exp (-(c*t))) := by
  let F := fun x=>if r x≤100 then ENNReal.ofReal (Real.exp (c*|f x|)) else 0
  have hF : Measurable F := Measurable.ite (measurableSet_le hr measurable_const)
    (((continuous_abs.measurable.comp hf).const_mul _).exp.ennreal_ofReal) measurable_const
  have hI : (∫⁻ x,F x ∂μ)≤ENNReal.ofReal (2*M) := by
    let P := fun x=>if r x≤100 then ENNReal.ofReal (Real.exp (c*f x)) else 0
    let Q := fun x=>if r x≤100 then ENNReal.ofReal (Real.exp ((-c)*f x)) else 0
    have hP : Measurable P := Measurable.ite (measurableSet_le hr measurable_const)
      ((hf.const_mul _).exp.ennreal_ofReal) measurable_const
    calc
      _≤∫⁻ x,P x+Q x ∂μ := by
        apply lintegral_mono
        intro x
        unfold F P Q
        by_cases h : r x≤100
        · simp only [if_pos h]
          by_cases hx : 0≤f x
          · rw [abs_of_nonneg hx];exact le_add_of_nonneg_right zero_le
          · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,neg_mul];exact le_add_of_nonneg_left zero_le
        · simp [h]
      _= (∫⁻ x,P x ∂μ)+(∫⁻ x,Q x ∂μ) := lintegral_add_left hP Q
      _≤ENNReal.ofReal M+ENNReal.ofReal M := add_le_add hplus hminus
      _=_ := by rw [←ENNReal.ofReal_add hM hM];ring_nf
  have hsub : {x|r x≤50 ∧ t< |f x| }⊆{x|ENNReal.ofReal (Real.exp (c*t))≤F x} := by
    intro x hx
    have h100 : r x≤100 := hx.1.trans (by norm_num)
    change ENNReal.ofReal (Real.exp (c*t))≤F x
    unfold F
    rw [if_pos h100]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2.le hc.le))
  have hε := mul_meas_ge_le_lintegral₀ (μ:=μ) hF.aemeasurable (ENNReal.ofReal (Real.exp (c*t)))
  have he : ENNReal.ofReal (Real.exp (-(c*t)))*ENNReal.ofReal (Real.exp (c*t))=1 := by
    rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add];simp
  calc
    _≤μ {x|ENNReal.ofReal (Real.exp (c*t))≤F x} := measure_mono hsub
    _=ENNReal.ofReal (Real.exp (-(c*t)))*(ENNReal.ofReal (Real.exp (c*t))*μ {x|ENNReal.ofReal (Real.exp (c*t))≤F x}) := by rw [←mul_assoc,he,one_mul]
    _≤ENNReal.ofReal (Real.exp (-(c*t)))*ENNReal.ofReal (2*M) := by gcongr;exact hε.trans hI
    _=_ := by rw [mul_comm,←ENNReal.ofReal_mul (by positivity)]

theorem initial_L_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α→ℝ)
    (hf : Measurable f) (c C C₁ M : ℝ) (hc : 0<c) (hC : 0<C)
    (hE : (∫⁻ x,ENNReal.ofReal (Real.exp (c*|f x|)) ∂μ)≤ENNReal.ofReal C) :
    μ {x|(M-C₁)/2< |f x| }≤ENNReal.ofReal (C*Real.exp (c*C₁/2)*Real.exp (-(c/2)*M)) := by
  calc
    _≤μ {x|(M-C₁)/2≤ |f x| } := by
      have hs : {x|(M-C₁)/2< |f x| }⊆{x|(M-C₁)/2≤ |f x| } := by
        intro x hx
        change (M-C₁)/2≤ |f x|
        exact le_of_lt (show (M-C₁)/2< |f x| from hx)
      exact measure_mono hs
    _≤(∫⁻ x,ENNReal.ofReal (Real.exp (c*|f x|)) ∂μ)*ENNReal.ofReal (Real.exp (-(c*((M-C₁)/2)))) :=
      chernoff_abs μ f hf.aemeasurable c _ hc
    _≤ENNReal.ofReal C*ENNReal.ofReal (Real.exp (-(c*((M-C₁)/2)))) := by gcongr
    _=_ := by
      have he : -(c*((M-C₁)/2))=c*C₁/2+(-(c/2)*M) := by ring
      rw [←ENNReal.ofReal_mul hC.le,he,Real.exp_add,←mul_assoc]

end ThermalChaos.StopProofs

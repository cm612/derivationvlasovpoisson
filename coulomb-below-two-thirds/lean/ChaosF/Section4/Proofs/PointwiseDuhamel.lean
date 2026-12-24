module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter Finset

/-- Exact Duhamel formula in either orientation, with zero launch
error in both position and velocity. -/
theorem pointwise_duhamel (a t h : ℝ) (_hh : 0<h) (X V F : ℝ→Pos)
    (hX : ∀ u∈uIcc a t,HasDerivAt X (V u) u)
    (hV : ∀ u∈uIcc a t,HasDerivAt V (F u) u)
    (hF : ContinuousOn F (uIcc a t)) (hX0 : X a=0) (hV0 : V a=0) :
    (h⁻¹ • X t,V t)=impulseVec h a t F := by
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt hV hF.intervalIntegrable
  rw [hV0,sub_zero] at hv
  have hVc := HasDerivAt.continuousOn hV
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt hX hVc.intervalIntegrable
  rw [hX0,sub_zero] at hx
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ=>t-u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub t
  have hib := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (fun u _=>(hd u).hasDerivWithinAt) (fun u hu=>(hV u hu).hasDerivWithinAt)
    (continuous_const.intervalIntegrable a t) hF.intervalIntegrable
  change (∫ u in a..t,(t-u) • F u)=(t-t) • V t-(t-a) • V a-∫ u in a..t,(-1:ℝ) • V u at hib
  rw [hV0,sub_self,zero_smul,smul_zero,sub_zero] at hib
  simp only [neg_smul,one_smul,intervalIntegral.integral_neg,zero_sub,neg_neg] at hib
  unfold impulseVec
  refine Prod.ext ?_ hv.symm
  rw [← hx,← hib,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [smul_smul,div_eq_mul_inv,mul_comm]

/-- An impulse has norm at most the scalar absolute force integral
on the unordered step whenever its length is at most h. -/
theorem pointwise_impulse_norm (a b h : ℝ) (hab : a≤b) (hh : 0<h) (hlen : b-a≤h)
    (back : Bool) (F : ℝ→Pos) (hF : ContinuousOn F (Icc a b)) :
    ‖impulseVec h (if back then b else a) (if back then a else b) F‖≤∫ u in a..b,‖F u‖ := by
  let s := if back then b else a
  let t := if back then a else b
  have hst : uIcc s t=Icc a b := by cases back <;> simp [s,t,uIcc_comm b a,uIcc_of_le hab]
  have hst' : uIoc s t=Ioc a b := by cases back <;> simp [s,t,uIoc_comm b a,uIoc_of_le hab]
  have hB (u : ℝ) (hu : u∈Icc a b) : |(t-u)/h|≤1 := by
    rw [abs_div,abs_of_pos hh,div_le_one hh]
    apply abs_le.mpr
    cases back <;> simp [t] <;> constructor <;> linarith [hu.1,hu.2]
  have hFi : IntegrableOn (fun u=>‖F u‖) (Ioc a b) := (hF.norm.intervalIntegrable_of_Icc hab).1
  have h1 : ‖∫ u in s..t,((t-u)/h) • F u‖≤∫ u in a..b,‖F u‖ := by
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    rw [hst',intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_on ?_ hFi measurableSet_Ioc
    · intro u hu; rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hB u (Ioc_subset_Icc_self hu))
    · exact (((show Continuous (fun u : ℝ=>(t-u)/h) by fun_prop).continuousOn.smul hF).norm.intervalIntegrable_of_Icc hab).1
  have h2 : ‖∫ u in s..t,F u‖≤∫ u in a..b,‖F u‖ := by
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq (by rw [hst',intervalIntegral.integral_of_le hab])
  change ‖impulseVec h s t F‖≤_
  rw [impulseVec,Prod.norm_def]
  exact max_le h1 h2

/-- Linearity of the impulse for a finite sum. -/
theorem pointwise_impulse_sum {ι : Type} (s : Finset ι) (h a b : ℝ) (F : ι→ℝ→Pos)
    (hF : ∀ i∈s,ContinuousOn (F i) (uIcc a b)) :
    impulseVec h a b (fun u=>∑ i∈s,F i u)=∑ i∈s,impulseVec h a b (F i) := by
  unfold impulseVec
  rw [show (fun u=>((b-u)/h) • ∑ i∈s,F i u)=fun u=>∑ i∈s,((b-u)/h) • F i u by funext u; rw [smul_sum]]
  have hi (i : ι) (hi : i∈s) : IntervalIntegrable (fun u=>((b-u)/h) • F i u) volume a b :=
    ((show Continuous (fun u : ℝ=>(b-u)/h) by fun_prop).continuousOn.smul (hF i hi)).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum hi,intervalIntegral.integral_finsetSum (fun i hi=>(hF i hi).intervalIntegrable)]
  classical
  clear hF hi
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp [his]
    rw [← ih]
    rfl
end ChaosF.Proofs

namespace ChaosF.Proofs
open Set MeasureTheory
theorem pointwise_impulse_sub (h a b : ℝ) (F G : ℝ→Pos)
    (hF : ContinuousOn F (uIcc a b)) (hG : ContinuousOn G (uIcc a b)) :
    impulseVec h a b (fun u=>F u-G u)=impulseVec h a b F-impulseVec h a b G := by
  have hc : ContinuousOn (fun u : ℝ=>(b-u)/h) (uIcc a b) := (show Continuous (fun u : ℝ=>(b-u)/h) by fun_prop).continuousOn
  have hiF : IntervalIntegrable (fun u=>((b-u)/h) • F u) volume a b := (hc.smul hF).intervalIntegrable
  have hiG : IntervalIntegrable (fun u=>((b-u)/h) • G u) volume a b := (hc.smul hG).intervalIntegrable
  unfold impulseVec
  simp only [smul_sub]
  rw [intervalIntegral.integral_sub hiF hiG,intervalIntegral.integral_sub hF.intervalIntegrable hG.intervalIntegrable]
  rfl
end ChaosF.Proofs

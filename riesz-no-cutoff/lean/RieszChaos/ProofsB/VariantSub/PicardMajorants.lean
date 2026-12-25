module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.JointPicardReg
public import RieszChaos.ProofsB.InfoData.PerturbBackwardGronwall

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped Interval
namespace VariantJointPicard
variable {J ell : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s)

theorem density_bound_mono {n j : ℕ} {a b : ℝ → ℝ} (h : P.DensityBound n j a)
    (hab : ∀ t ∈ Icc 0 T,a t ≤ b t) : P.DensityBound n j b :=
  fun t q hq=>(h t q hq).trans (hab _ (P.clamp_abs_mem t))

theorem path_bound_mono {n j : ℕ} {a b : ℝ → ℝ} (h : P.PathBound n j a)
    (hab : ∀ t ∈ Icc 0 T,a t ≤ b t) : P.PathBound n j b :=
  fun t ht σ hσ r hr q hq=>(h t ht σ hσ r hr q hq).trans (hab t ht)

end VariantJointPicard

/-- A continuous nonnegative majorant has a bounded primitive, and
the scalar Picard recursion can be dominated by the same exponential
uniformly over all ranks. -/
theorem variant_primitive_le_const {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T,u t ≤ B) :
    ∀ t ∈ Icc 0 T,∫ r in 0..t,u r ≤ T*B := by
  intro t ht
  have H : ∫ r in 0..t,u r ≤ ∫ r in 0..t,B := by
    exact intervalIntegral.integral_mono_on ht.1
      ((hu.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      intervalIntegrable_const (fun r hr=>hb r ⟨hr.1,hr.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_right ht.2 hB)

theorem variant_first_majorant_algebra {T K C : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 T)) (hun : ∀ t ∈ Icc 0 T,0 ≤ u t) :
    let E := Real.exp ((1+K)*T)
    ∀ t ∈ Icc 0 T, max 1 ((1+∫ r in 0..t,1+C*u r)*Real.exp ((1+K)*t)) ≤ 
      1+E*(1+T)+(E*C)*∫ r in 0..t,u r := by
  dsimp only
  intro t ht
  let E := Real.exp ((1+K)*T)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hI : IntervalIntegrable u volume 0 t := (hu.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hIn : 0 ≤ ∫ r in 0..t,u r := intervalIntegral.integral_nonneg ht.1
    (fun r hr=>hun r ⟨hr.1,hr.2.trans ht.2⟩)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hI.const_mul C),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,intervalIntegral.integral_const_mul]
  apply max_le
  · nlinarith [mul_nonneg hE (by linarith : 0 ≤ 1+T),mul_nonneg (mul_nonneg hE hC) hIn]
  · calc
      _ = (1+t+C*(∫ r in 0..t,u r))*Real.exp ((1+K)*t) := by ring
      _  ≤  (1+t+C*(∫ r in 0..t,u r))*E := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (show 0 ≤ 1+t+C*(∫ r in 0..t,u r) by linarith [ht.1,mul_nonneg hC hIn])
        exact mul_le_mul_of_nonneg_left ht.2 (by linarith)
      _  ≤  _ := by nlinarith [mul_le_mul_of_nonneg_right ht.2 hE]

theorem variant_top_majorant_algebra {T L C : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 T)) (hun : ∀ t ∈ Icc 0 T,0 ≤ u t) :
    let E := Real.exp (L*T)
    ∀ t ∈ Icc 0 T,(∫ r in 0..t,L*(1+(1+C*u r)))*Real.exp (L*t) ≤ 
      (2*L*T)*E+(L*C*E)*∫ r in 0..t,u r := by
  dsimp only
  intro t ht
  let E := Real.exp (L*T)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hI : IntervalIntegrable u volume 0 t := (hu.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hIn : 0 ≤ ∫ r in 0..t,u r := intervalIntegral.integral_nonneg ht.1
    (fun r hr=>hun r ⟨hr.1,hr.2.trans ht.2⟩)
  have he : (fun r=>L*(1+(1+C*u r)))=fun r=>2*L+(L*C)*u r := by funext r; ring
  rw [he,intervalIntegral.integral_add intervalIntegrable_const (hI.const_mul _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul]
  calc
    _  ≤  (t*(2*L)+(L*C)*(∫ r in 0..t,u r))*E := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL))
        (add_nonneg (mul_nonneg ht.1 (by positivity : 0 ≤ 2*L)) (mul_nonneg (mul_nonneg hL hC) hIn))
    _  ≤  _ := by nlinarith [mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (by positivity : 0 ≤ 2*L) hE)]

end RieszChaos.ProofsB

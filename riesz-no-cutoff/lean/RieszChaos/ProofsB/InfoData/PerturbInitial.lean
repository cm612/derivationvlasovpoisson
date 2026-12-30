module
public import RieszChaos.ProofsB.InfoData.PerturbInterface
public import RieszChaos.Proofs.Mass

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset
open scoped BigOperators

/-- The dyadic amplitudes make even the full pointwise sum over the
active block uniformly bounded, not merely each coordinate. -/
theorem w1_perturb_amplitude {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (r : ℕ) (hr : r≤M+10) :
    a*(m:ℝ)^(3+r)≤1 := by
  have hm : (1:ℝ)≤m := by exact_mod_cast (show 1≤m from (by have := H.m_ge; omega))
  have hmp : (0:ℝ)<m := zero_lt_one.trans_le hm
  calc
    _ ≤ (m:ℝ)^(-(M+25:ℝ))*(m:ℝ)^(3+r) :=
      mul_le_mul_of_nonneg_right H.a_small (by positivity)
    _ = (m:ℝ)^(-(M+25:ℝ))*(m:ℝ)^((3+r:ℕ):ℝ) := by rw [Real.rpow_natCast]
    _ = (m:ℝ)^(-(M+25:ℝ)+((3+r:ℕ):ℝ)) := (Real.rpow_add hmp _ _).symm
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm (by
      push_cast
      have hr' : (r:ℝ)≤M+10 := by exact_mod_cast hr
      linarith)

theorem w1_perturb_potential_bound {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (z : Phase) :
    |Real.sin (L*(velocity z) 0)+B z+∑ i,η i*h i z|≤1+3*C 0 := by
  have hB := H.background_bound 0 (by omega) z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hB
  have hs := H.bumps_bound 0 (by omega) z
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, add_zero] at hs
  have hsum : |∑ i,η i*h i z|≤2*C 0 := by
    calc
      _ ≤ ∑ i,|η i*h i z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i,2*a*|h i z| := sum_le_sum fun i _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hη i) (abs_nonneg _)
      _ = 2*a*∑ i,|h i z| := (mul_sum _ _ _).symm
      _ ≤ 2*a*(C 0*(m:ℝ)^3) :=
        mul_le_mul_of_nonneg_left hs (by linarith [H.a_pos])
      _ = 2*C 0*(a*(m:ℝ)^3) := by ring
      _ ≤ 2*C 0 := by
        have h := w1_perturb_amplitude H 0 (by omega)
        simp only [add_zero] at h
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg 0)) h
  have hsin : |Real.sin (L*(velocity z) 0)|≤1 := Real.abs_sin_le_one _
  exact (abs_add_le _ _).trans (by
    linarith only [abs_add_le (Real.sin (L*(velocity z) 0)) (B z),hsin,hB,hsum])

/-- An integrable exponential envelope, using only the already
checked polynomial bracket moment and the elementary exponential series. -/
theorem w1_perturb_exp_integrable :
    Integrable (fun z : Phase=>Real.exp (-japaneseBracket z)) := by
  have H := (RieszChaos.Proofs.pr_jb_rpow_integrable (r:=8) (by norm_num)).const_mul (Nat.factorial 8:ℝ)
  have hc := Real.continuous_exp.comp (continuous_neg.comp japaneseBracket_continuous)
  refine H.mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hj := japaneseBracket_pos z
  have hpow := Real.pow_div_factorial_le_exp (japaneseBracket z) hj.le 8
  have he : japaneseBracket z ^ (8:ℝ) = japaneseBracket z ^ (8:ℕ) := by
    rw [show (8:ℝ)=((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.exp_neg,Real.rpow_neg hj.le,he]
  have hp : 0<japaneseBracket z^8/(Nat.factorial 8:ℝ) := by positivity
  calc
    _ ≤ (japaneseBracket z^8/(Nat.factorial 8:ℝ))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) hp).mpr hpow
    _ = _ := by field_simp

/-- Uniform two-sided envelope of the actual unnormalised initial
condition (including all varying coordinates), with constants
independent of L, m and the parameter dimension. -/
theorem w1_perturb_weight_bounds {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (z : Phase) :
    Real.exp (-(1+3*C 0))*Real.exp (-japaneseBracket z)≤w1PerturbWeight L B h η z ∧
      w1PerturbWeight L B h η z≤Real.exp (1+3*C 0)*Real.exp (-japaneseBracket z) := by
  have habs := abs_le.mp (w1_perturb_potential_bound H η hη L z)
  unfold w1PerturbWeight
  rw [←Real.exp_add,←Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith [habs.1]),
    Real.exp_le_exp.mpr (by linarith [habs.2])⟩

/-- Actual eq:perturb is positive, integrable, and normalised. -/
theorem w1_perturb_initial_mass {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) (L : ℝ) :
    Integrable (w1PerturbDatum L B h η) ∧
      (∀ z,0<w1PerturbDatum L B h η z) ∧
      (∫ z,w1PerturbDatum L B h η z)=1 := by
  have hB : Continuous B := H.background_reg.continuous
  have hh : ∀ i,Continuous (h i) := fun i=>(H.bump_reg i).continuous
  have hv : Continuous (fun z : Phase=>(velocity z) 0) := by
    unfold velocity
    fun_prop
  have hs : Continuous (fun z : Phase=>∑ i,η i*h i z) :=
    continuous_finsetSum _ (fun i _=>continuous_const.mul (hh i))
  have hc : Continuous (w1PerturbWeight L B h η) := by
    unfold w1PerturbWeight
    exact Real.continuous_exp.comp
      (((continuous_neg.comp japaneseBracket_continuous).add (Real.continuous_sin.comp (continuous_const.mul hv))).add hB |>.add hs)
  have hi : Integrable (w1PerturbWeight L B h η) := by
    refine (w1_perturb_exp_integrable.const_mul (Real.exp (1+3*C 0))).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (show 0<w1PerturbWeight L B h η z by unfold w1PerturbWeight; exact Real.exp_pos _)]
    exact (w1_perturb_weight_bounds H η hη L z).2
  have hZ : 0<∫ z,w1PerturbWeight L B h η z := by
    unfold w1PerturbWeight at hi ⊢
    exact MeasureTheory.integral_exp_pos hi
  refine ⟨hi.div_const _,fun z=>div_pos (Real.exp_pos _) hZ,?_⟩
  unfold w1PerturbDatum
  rw [integral_div]
  exact div_self hZ.ne'

end RieszChaos.ProofsB

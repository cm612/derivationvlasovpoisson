module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

theorem gaussian_log_quadratic_bound (b : ℝ) (hb : |b|  ≤  1/4) :
    -b-(Real.log (1-2*b))/2  ≤  2*b^2 := by
  have hB := abs_le.mp hb
  let F := fun x : ℝ=>2*x^2+x+Real.log (1-2*x)/2
  have hd (x : ℝ) (hx : x ≤ 1/4) :
      HasDerivAt F (2*x*(1-4*x)/(1-2*x)) x := by
    have hn : 1-2*x≠0 := by linarith
    have h1 := ((hasDerivAt_pow 2 x).const_mul 2).add (hasDerivAt_id x)
    have h2 := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul 2)
    have h3 := ((Real.hasDerivAt_log hn).comp x h2).div_const 2
    convert h1.add h3 using 1
    · ext y; simp [F,id_def] <;> ring
    · simp [id_def]; field_simp; ring
  have hpos : MonotoneOn F (Icc (0:ℝ) (1/4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx=>(hd x hx.2).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0:ℝ) (1/4) := interior_subset hx
      exact (hd x hx'.2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0:ℝ) (1/4) := interior_subset hx
      rw [(hd x hx'.2).deriv]
      have hh : 0 ≤ 1-4*x := by linarith [hx'.2]
      have hh' : 0 ≤ 1-2*x := by linarith [hx'.2]
      have hx0 := hx'.1
      positivity
  have hneg : AntitoneOn F (Icc (-(1/4):ℝ) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx=>(hd x (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Icc (-(1/4):ℝ) 0 := interior_subset hx
      exact (hd x (by linarith [hx'.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (-(1/4):ℝ) 0 := interior_subset hx
      rw [(hd x (by linarith [hx'.2])).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.2]) (by linarith [hx'.2])) (by linarith [hx'.2])
  have hF0 : F 0=0 := by simp [F]
  have hF : 0 ≤ F b := by
    rw [←hF0]
    rcases le_total 0 b with h|h
    · exact hpos (by norm_num) ⟨h,hB.2⟩ h
    · exact hneg ⟨hB.1,h⟩ (by norm_num) h
  dsimp [F] at hF
  linarith

theorem gaussian_quadratic_mgf_bound_proof (b : ℝ) (hb : |b|  ≤  1 / 4) :
    (∫ x : ℝ, Real.exp (b * (x ^ 2 - 1)) ∂(gaussianReal 0 1))  ≤ 
      Real.exp (2 * b ^ 2) := by
  have hb' := abs_le.mp hb
  have hpos : 0<(1/2:ℝ)-b := by linarith
  have hden : 0<1-2*b := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  have he (x:ℝ) : gaussianPDFReal 0 1 x • Real.exp (b*(x^2-1)) =
      ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-b)) * Real.exp (-((1/2:ℝ)-b)*x^2) := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
    rw [mul_assoc,←Real.exp_add]
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian]
  have hval : ((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-b))*Real.sqrt (Real.pi/((1/2:ℝ)-b)) =
      Real.exp (-b) * (Real.sqrt (1-2*b))⁻¹ := by
    have h : Real.sqrt (Real.pi/((1/2:ℝ)-b)) =
        Real.sqrt (2*Real.pi) / Real.sqrt (1-2*b) := by
      rw [←Real.sqrt_div (by positivity)]
      congr 1
      field_simp
      try ring
    rw [h]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0<2*Real.pi),Real.sqrt_ne_zero'.mpr hden]
  rw [hval]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity : (Real.sqrt (1-2*b))⁻¹≠0),Real.log_exp,Real.log_inv,Real.log_sqrt hden.le]
  simp only [Real.log_exp]; linarith [gaussian_log_quadratic_bound b hb]

end RieszChaos.Proofs

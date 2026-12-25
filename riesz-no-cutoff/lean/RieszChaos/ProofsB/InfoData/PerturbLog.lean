module
public import RieszChaos.ProofsB.InfoData.PerturbInitial
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

theorem w1_jb_smooth : ContDiff ℝ (⊤ : ℕ∞) japaneseBracket := by
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase=>‖z.1‖^2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase=>‖z.2‖^2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  unfold japaneseBracket phaseNormSq
  exact (contDiff_const.add (h₁.add h₂)).sqrt (fun z=>by positivity)

theorem w1_jb_component_le (z : Phase) : ‖z.1‖≤japaneseBracket z ∧ ‖z.2‖≤japaneseBracket z := by
  unfold japaneseBracket phaseNormSq
  constructor <;> apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2 <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]

/-- Uniform first phase derivative of the bracket, in the product
norm used by Lean. The constant is immaterial and independent of z. -/
theorem w1_jb_fderiv_bound (z : Phase) : ‖fderiv ℝ japaneseBracket z‖≤2 := by
  let P := ContinuousLinearMap.fst ℝ Pos Pos
  let Q := ContinuousLinearMap.snd ℝ Pos Pos
  have h₁ := (P.hasFDerivAt (x:=z)).norm_sq
  have h₂ := (Q.hasFDerivAt (x:=z)).norm_sq
  let D := (2 • innerSL ℝ z.1).comp P+(2 • innerSL ℝ z.2).comp Q
  have hD : HasFDerivAt (fun w : Phase=>1+phaseNormSq w) D z := by
    unfold phaseNormSq D
    exact (h₁.add h₂).const_add 1
  have h0 : 1+phaseNormSq z≠0 := ne_of_gt (by linarith [phaseNormSq_nonneg z])
  have h := hD.sqrt h0
  unfold japaneseBracket
  rw [h.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hb₁ : ‖(2 • innerSL ℝ z.1).comp P‖≤2*‖z.1‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ (2:ℝ)*‖innerSL ℝ z.1‖*1 := mul_le_mul (by simpa using (norm_nsmul_le (n:=2) (a:=innerSL ℝ z.1)))
        (ContinuousLinearMap.norm_fst_le ℝ Pos Pos) (norm_nonneg _) (by positivity)
      _ = _ := by rw [innerSL_apply_norm,mul_one]
  have hb₂ : ‖(2 • innerSL ℝ z.2).comp Q‖≤2*‖z.2‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ (2:ℝ)*‖innerSL ℝ z.2‖*1 := mul_le_mul (by simpa using (norm_nsmul_le (n:=2) (a:=innerSL ℝ z.2)))
        (ContinuousLinearMap.norm_snd_le ℝ Pos Pos) (norm_nonneg _) (by positivity)
      _ = _ := by rw [innerSL_apply_norm,mul_one]
  have hnorm : ‖D‖≤4*japaneseBracket z := by
    exact (norm_add_le _ _).trans (by linarith only [hb₁,hb₂,(w1_jb_component_le z).1,(w1_jb_component_le z).2])
  change 1/(2*japaneseBracket z)*‖D‖≤2
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (mul_pos (by norm_num) (japaneseBracket_pos z))]
  linarith

/-- Uniform first-order bound of the log of the precise initial
datum, suitable for the existing uniform local C¹ theory. -/
theorem w1_perturb_log_bounds {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (z : Phase) :
    ‖fderiv ℝ (fun w=>Real.log (w1PerturbDatum L B h η w)) z‖≤
      2+|L|+3*C 1 ∧
    ‖fderiv ℝ (fun w=>Real.log (w1PerturbDatum L B h η w)) z-
      (Real.cos (L*(velocity z) 0)) • L •
        ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos))‖≤2+3*C 1 := by
  let Q : Phase→L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hQ : ‖Q‖≤1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hproj : ‖EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)‖≤1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_ 
      change |v 0|≤1*‖v‖
      simpa only [one_mul,Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) v (0:Fin 3))
    exact (mul_le_mul hproj (ContinuousLinearMap.norm_snd_le ℝ Pos Pos) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsin := (Q.hasFDerivAt (x:=z)).const_mul L |>.sin
  have hB : HasFDerivAt B (fderiv ℝ B z) z :=
    (H.background_reg.differentiable (by norm_cast) z).hasFDerivAt
  have hh (i : Fin ell) : HasFDerivAt (h i) (fderiv ℝ (h i) z) z :=
    ((H.bump_reg i).differentiable (by norm_cast) z).hasFDerivAt
  have hsum : HasFDerivAt (fun w=>∑ i,η i*h i w) (∑ i,η i • fderiv ℝ (h i) z) z := by
    convert HasFDerivAt.sum (u:=Finset.univ) (fun i _=>(hh i).const_mul (η i)) using 1
    funext w
    simp
  have hlog :
      (fun w=>Real.log (w1PerturbDatum L B h η w))=fun w=>
        -japaneseBracket w+Real.sin (L*Q w)+B w+(∑ i,η i*h i w)-
          Real.log (∫ y,w1PerturbWeight L B h η y) := by
    funext w
    have hZ : 0<∫ y,w1PerturbWeight L B h η y := by
      have hp := (w1_perturb_initial_mass H η hη L).2.1 w
      unfold w1PerturbDatum at hp
      exact (div_pos_iff.mp hp).resolve_right (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
    unfold w1PerturbDatum
    rw [Real.log_div (show w1PerturbWeight L B h η w≠0 from (Real.exp_pos _).ne') hZ.ne']
    have he : Real.log (w1PerturbWeight L B h η w) =
      -japaneseBracket w+Real.sin (L*Q w)+B w+(∑ i,η i*h i w) := by
        unfold w1PerturbWeight
        rw [Real.log_exp]
        rfl
    rw [he]
  rw [hlog]
  have hd := ((w1_jb_smooth.differentiable (by simp) z).hasFDerivAt.neg.add hsin |>.add hB |>.add hsum).sub_const (Real.log (∫ y,w1PerturbWeight L B h η y))
  have hdf := hd.fderiv
  simp only [Pi.add_apply,Pi.neg_apply] at hdf
  rw [hdf]
  have hb : ‖fderiv ℝ B z‖≤C 1 := by
    have H' := H.background_bound 1 (by omega) z
    rwa [norm_iteratedFDeriv_one] at H'
  have hhb := H.bumps_bound 1 (by omega) z
  simp only [norm_iteratedFDeriv_one] at hhb
  have hsumNorm : ‖∑ i,η i • fderiv ℝ (h i) z‖≤2*C 1 := by
    calc
      _ ≤ ∑ i,‖η i • fderiv ℝ (h i) z‖ := norm_sum_le _ _
      _ ≤ ∑ i,2*a*‖fderiv ℝ (h i) z‖ := sum_le_sum fun i _=>by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hη i) (norm_nonneg _)
      _ = 2*a*(∑ i,‖fderiv ℝ (h i) z‖) := (mul_sum _ _ _).symm
      _ ≤ 2*a*(C 1*(m:ℝ)^(3+1)) :=
        mul_le_mul_of_nonneg_left hhb (by linarith [H.a_pos])
      _ = 2*C 1*(a*(m:ℝ)^(3+1)) := by ring
      _ ≤ 2*C 1 :=
        mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg 1))
          (w1_perturb_amplitude H 1 (by omega))
  have hsinNorm : ‖Real.cos (L*Q z) • (L • Q)‖≤|L| := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ 1 * (|L| * 1) := mul_le_mul (Real.abs_cos_le_one _)
        (mul_le_mul_of_nonneg_left hQ (abs_nonneg _)) (by positivity) (by positivity)
      _ = _ := by ring
  let A := -fderiv ℝ japaneseBracket z
  let X := Real.cos (L*Q z) • L • Q
  let Y := fderiv ℝ B z
  let Z := ∑ i,η i • fderiv ℝ (h i) z
  change ‖A+X+Y+Z‖≤_ ∧ ‖A+X+Y+Z-X‖≤_
  have hA : ‖A‖≤2 := by unfold A; rw [norm_neg]; exact w1_jb_fderiv_bound z
  constructor
  · have h₁ := norm_add_le A X
    have h₂ := norm_add_le (A+X) Y
    have h₃ := norm_add_le (A+X+Y) Z
    change ‖X‖≤|L| at hsinNorm
    change ‖Y‖≤C 1 at hb
    change ‖Z‖≤2*C 1 at hsumNorm
    linarith only [h₁,h₂,h₃,hA,hsinNorm,hb,hsumNorm]
  · rw [show A+X+Y+Z-X=A+Y+Z by abel]
    have h₁ := norm_add_le A Y
    have h₂ := norm_add_le (A+Y) Z
    change ‖Y‖≤C 1 at hb
    change ‖Z‖≤2*C 1 at hsumNorm
    linarith only [h₁,h₂,hA,hb,hsumNorm]

theorem w1_perturb_log_deriv {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (z : Phase) :
    ‖fderiv ℝ (fun w=>Real.log (w1PerturbDatum L B h η w)) z‖≤
      2+|L|+3*C 1 :=
  (w1_perturb_log_bounds H η hη L z).1

end RieszChaos.ProofsB

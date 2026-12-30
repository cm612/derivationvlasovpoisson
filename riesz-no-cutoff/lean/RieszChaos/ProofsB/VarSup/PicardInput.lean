module

public import RieszChaos.ProofsB.VarSup.TiltMass
public import RieszChaos.ProofsB.VarSup.MixtureJets
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import RieszChaos.Proofs.Mass
public import RieszChaos.Setting.ParticleFlow
public import CoulombCutoff.Infra.VP.LocalIteration
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux

/-! # The resampled perturbation and its normalisation

Adapted from the InfoData estimates for PerturbInterface, PerturbInitial, PerturbLog, PerturbLocal.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open MeasureTheory Set
open scoped BigOperators

noncomputable def PerturbWeight {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) (z : Phase) : ℝ :=
  Real.exp (-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+
    ∑ i,η i*h i z)

noncomputable def PerturbDatum {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) (z : Phase) : ℝ :=
  PerturbWeight L B h η z / ∫ w,PerturbWeight L B h η w

structure PerturbInput (M m ell : ℕ) (a : ℝ) (C : ℕ→ℝ)
    (B : Phase→ℝ) (h : Fin ell→Phase→ℝ) : Prop where
  M_ge : 6≤M
  m_ge : 2≤m
  a_pos : 0<a
  a_small : a≤(m:ℝ)^(-(M+25:ℝ))
  const_nonneg : ∀ r,0≤C r
  background_reg : ContDiff ℝ ((M+10:ℕ):ℕ∞) B
  bump_reg : ∀ i,ContDiff ℝ ((M+10:ℕ):ℕ∞) (h i)
  background_bound : ∀ r≤M+10,∀ z,‖iteratedFDeriv ℝ r B z‖≤C r
  bumps_bound : ∀ r≤M+10,∀ z,∑ i,‖iteratedFDeriv ℝ r (h i) z‖≤C r*(m:ℝ)^(3+r)

end

section
open MeasureTheory Set Finset
open scoped BigOperators

theorem perturb_amplitude {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h) (r : ℕ) (hr : r≤M+10) :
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

theorem perturb_potential_bound {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h)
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
        have h := perturb_amplitude H 0 (by omega)
        simp only [add_zero] at h
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg 0)) h
  have hsin : |Real.sin (L*(velocity z) 0)|≤1 := Real.abs_sin_le_one _
  exact (abs_add_le _ _).trans (by
    linarith only [abs_add_le (Real.sin (L*(velocity z) 0)) (B z),hsin,hB,hsum])

theorem perturb_weight_bounds {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (z : Phase) :
    Real.exp (-(1+3*C 0))*Real.exp (-japaneseBracket z)≤PerturbWeight L B h η z ∧
      PerturbWeight L B h η z≤Real.exp (1+3*C 0)*Real.exp (-japaneseBracket z) := by
  have habs := abs_le.mp (perturb_potential_bound H η hη L z)
  unfold PerturbWeight
  rw [←Real.exp_add,←Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith [habs.1]),
    Real.exp_le_exp.mpr (by linarith [habs.2])⟩

theorem perturb_initial_mass {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) (L : ℝ) :
    Integrable (PerturbDatum L B h η) ∧
      (∀ z,0<PerturbDatum L B h η z) ∧
      (∫ z,PerturbDatum L B h η z)=1 := by
  have hB : Continuous B := H.background_reg.continuous
  have hh : ∀ i,Continuous (h i) := fun i=>(H.bump_reg i).continuous
  have hv : Continuous (fun z : Phase=>(velocity z) 0) := by
    unfold velocity
    fun_prop
  have hs : Continuous (fun z : Phase=>∑ i,η i*h i z) :=
    continuous_finsetSum _ (fun i _=>continuous_const.mul (hh i))
  have hc : Continuous (PerturbWeight L B h η) := by
    unfold PerturbWeight
    exact Real.continuous_exp.comp
      (((continuous_neg.comp (show Continuous japaneseBracket by unfold japaneseBracket phaseNormSq; fun_prop)).add (Real.continuous_sin.comp (continuous_const.mul hv))).add hB |>.add hs)
  have hi : Integrable (PerturbWeight L B h η) := by
    refine (varSup_exp_integrable.const_mul (Real.exp (1+3*C 0))).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (show 0<PerturbWeight L B h η z by unfold PerturbWeight; exact Real.exp_pos _)]
    exact (perturb_weight_bounds H η hη L z).2
  have hZ : 0<∫ z,PerturbWeight L B h η z := by
    unfold PerturbWeight at hi ⊢
    exact MeasureTheory.integral_exp_pos hi
  refine ⟨hi.div_const _,fun z=>div_pos (Real.exp_pos _) hZ,?_⟩
  unfold PerturbDatum
  rw [integral_div]
  exact div_self hZ.ne'

end

section
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

theorem jb_smooth : ContDiff ℝ (⊤ : ℕ∞) japaneseBracket := by
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase=>‖z.1‖^2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase=>‖z.2‖^2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  unfold japaneseBracket phaseNormSq
  exact (contDiff_const.add (h₁.add h₂)).sqrt (fun z=>by positivity)

theorem jb_component_le (z : Phase) : ‖z.1‖≤japaneseBracket z ∧ ‖z.2‖≤japaneseBracket z := by
  unfold japaneseBracket phaseNormSq
  constructor <;> apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2 <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]

theorem jb_fderiv_bound (z : Phase) : ‖fderiv ℝ japaneseBracket z‖≤2 := by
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
    exact (norm_add_le _ _).trans (by linarith only [hb₁,hb₂,(jb_component_le z).1,(jb_component_le z).2])
  change 1/(2*japaneseBracket z)*‖D‖≤2
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (mul_pos (by norm_num) (japaneseBracket_pos z))]
  linarith

theorem perturb_log_bounds {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (z : Phase) :
    ‖fderiv ℝ (fun w=>Real.log (PerturbDatum L B h η w)) z‖≤
      2+|L|+3*C 1 ∧
    ‖fderiv ℝ (fun w=>Real.log (PerturbDatum L B h η w)) z-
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
      (fun w=>Real.log (PerturbDatum L B h η w))=fun w=>
        -japaneseBracket w+Real.sin (L*Q w)+B w+(∑ i,η i*h i w)-
          Real.log (∫ y,PerturbWeight L B h η y) := by
    funext w
    have hZ : 0<∫ y,PerturbWeight L B h η y := by
      have hp := (perturb_initial_mass H η hη L).2.1 w
      unfold PerturbDatum at hp
      exact (div_pos_iff.mp hp).resolve_right (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
    unfold PerturbDatum
    rw [Real.log_div (show PerturbWeight L B h η w≠0 from (Real.exp_pos _).ne') hZ.ne']
    have he : Real.log (PerturbWeight L B h η w) =
      -japaneseBracket w+Real.sin (L*Q w)+B w+(∑ i,η i*h i w) := by
        unfold PerturbWeight
        rw [Real.log_exp]
        rfl
    rw [he]
  rw [hlog]
  have hd := ((jb_smooth.differentiable (by simp) z).hasFDerivAt.neg.add hsin |>.add hB |>.add hsum).sub_const (Real.log (∫ y,PerturbWeight L B h η y))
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
          (perturb_amplitude H 1 (by omega))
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
  have hA : ‖A‖≤2 := by unfold A; rw [norm_neg]; exact jb_fderiv_bound z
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

theorem perturb_log_deriv {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L : ℝ) (z : Phase) :
    ‖fderiv ℝ (fun w=>Real.log (PerturbDatum L B h η w)) z‖≤
      2+|L|+3*C 1 :=
  (perturb_log_bounds H η hη L z).1

end

section
open MeasureTheory Set Finset

theorem perturb_contDiff {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h) (η : ParameterSpace ell) (L : ℝ) :
    ContDiff ℝ ((M+10:ℕ):ℕ∞) (PerturbDatum L B h η) := by
  have hv : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>(velocity z) 0) := by
    change ContDiff ℝ _ (fun z : Phase=>
      ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)) z)
    exact ContinuousLinearMap.contDiff _
  have hs : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>∑ i,η i*h i z) :=
    ContDiff.sum (fun i _=>contDiff_const.mul (H.bump_reg i))
  have hj : ContDiff ℝ ((M+10:ℕ):ℕ∞) japaneseBracket := jb_smooth.of_le (by simp)
  have hsin : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>Real.sin (L*(velocity z) 0)) :=
    (contDiff_const.mul hv).sin
  have hd := (hj.neg.add hsin).add H.background_reg |>.add hs
  unfold PerturbDatum PerturbWeight
  exact hd.exp.div_const _

end

end RieszChaos.ProofsB.VarSupPicard

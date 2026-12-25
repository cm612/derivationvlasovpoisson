module

public import ChaosF.Section7.Proofs.SignedIncrRadialJets
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace ChaosF.S7
open S6
open scoped ContDiff

/-- The rounded inverse-power row kernel and its two derivative jets
have the same spatial majorant in normalized coordinates. -/
theorem signed_incr_soft_radial_jets (κ : ℝ) (hκ : 0≤κ) :
    let G := fun x : Pos => 1+‖x‖^2
    let f := fun x => (G x)^(-κ)
    ContDiff ℝ 2 f ∧ ∀ x : Pos,
      ‖fderiv ℝ f x‖ ≤ 2*κ*f x ∧
      ‖iteratedFDeriv ℝ 2 f x‖ ≤ (2*κ+4*κ*(κ+1))*f x := by
  let G : Pos → ℝ := fun x => 1+‖x‖^2
  let f := fun x => (G x)^(-κ)
  let A := fun x => (G x)^(-κ-1)
  let U := fun x => (G x)^(-κ-2)
  let B : Pos →L[ℝ] (Pos →L[ℝ] ℝ) := innerSL ℝ
  have hG (x : Pos) : 0<G x := by unfold G; positivity
  have hG1 (x : Pos) : 1≤G x := by unfold G; linarith [sq_nonneg ‖x‖]
  have hf₀ (x : Pos) : 0≤f x := Real.rpow_nonneg (hG x).le _
  have hA₀ (x : Pos) : 0≤A x := Real.rpow_nonneg (hG x).le _
  have hU₀ (x : Pos) : 0≤U x := Real.rpow_nonneg (hG x).le _
  have hgC : ContDiff ℝ 2 G := contDiff_const.add (contDiff_norm_sq ℝ)
  have hfC : ContDiff ℝ 2 f := hgC.rpow_const_of_ne (fun x => (hG x).ne')
  have hd (x : Pos) : HasFDerivAt G ((2:ℝ) • B x) x := by
    simpa only [G,B,two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hA (x : Pos) : HasFDerivAt A (((-κ-1)*U x) • ((2:ℝ) • B x)) x := by
    have hh := (hd x).rpow_const (p := -κ-1) (Or.inl (hG x).ne')
    change HasFDerivAt A (((-κ-1) * (G x)^(-κ-1-1)) • ((2:ℝ) • B x)) x at hh
    rwa [show -κ-1-1 = -κ-2 by ring] at hh
  have hF (x : Pos) : fderiv ℝ f x = ((-2*κ)*A x) • B x := by
    have hh := ((hd x).rpow_const (p := -κ) (Or.inl (hG x).ne')).fderiv
    change fderiv ℝ f x = (-κ*A x) • ((2:ℝ) • B x) at hh
    rw [hh,smul_smul]
    congr 1
    ring
  have hBG : ‖B‖≤1 := norm_innerSL_le ℝ
  have hBA (x : Pos) : ‖B x‖=‖x‖ := innerSL_apply_norm _ _
  have hAG (x : Pos) : A x*G x=f x := by
    change (G x)^(-κ-1)*G x=(G x)^(-κ)
    nth_rw 2 [←Real.rpow_one (G x)]
    rw [←Real.rpow_add (hG x)]
    congr 1
    ring
  have hUG (x : Pos) : U x*G x=A x := by
    change (G x)^(-κ-2)*G x=(G x)^(-κ-1)
    nth_rw 2 [←Real.rpow_one (G x)]
    rw [←Real.rpow_add (hG x)]
    congr 1
    ring
  refine ⟨hfC,fun x => ⟨?_,?_⟩⟩
  · rw [hF,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hA₀ x),
      show |(-2:ℝ)*κ|=2*κ by rw [abs_mul,abs_of_nonneg hκ]; norm_num,hBA]
    have hg : ‖x‖≤G x := by unfold G; nlinarith [sq_nonneg (‖x‖-1)]
    calc
      _ ≤ 2*κ*A x*G x := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by change _=2*κ*f x; rw [mul_assoc,hAG]
  · let c := fun y => (-2*κ)*A y
    have hc (y : Pos) :
        HasFDerivAt c ((4*κ*(κ+1)*U y) • B y) y := by
      have hh := (hA y).const_mul (-2*κ)
      change HasFDerivAt c ((-2*κ) • (((-κ-1)*U y) • ((2:ℝ) • B y))) y at hh
      rwa [smul_smul,smul_smul,show (-2*κ)*((-κ-1)*U y)*2 = 4*κ*(κ+1)*U y by ring] at hh
    have heq : fderiv ℝ f = fun y => c y • B y := funext hF
    have hdd := ((hc x).smul B.hasFDerivAt).fderiv
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    change ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ _
    rw [heq,show (fun y => c y • B y) = (c • (B : Pos → Pos →L[ℝ] ℝ) : Pos → Pos →L[ℝ] ℝ) from rfl,hdd]
    change ‖c x • B + (((4*κ*(κ+1)*U x) • B x).smulRight (B x))‖ ≤ _
    refine (norm_add_le (c x • B) (((4*κ*(κ+1)*U x) • B x).smulRight (B x))).trans ?_
    have hc₀ : ‖c x‖=2*κ*A x := by
      unfold c
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hA₀ x),abs_of_nonpos (by nlinarith : (-2:ℝ)*κ≤0)]
      ring
    have hcB : ‖c x • B‖ ≤ ‖c x‖ := (ContinuousLinearMap.opNorm_smul_le (c x) B).trans
      (mul_le_of_le_one_right (norm_nonneg (c x)) hBG)
    rw [hc₀] at hcB
    have hsm : ‖(4*κ*(κ+1)*U x) • B x‖ = (4*κ*(κ+1)*U x)*‖x‖ := by
      rw [norm_smul,hBA,Real.norm_of_nonneg (by positivity : 0≤4*κ*(κ+1)*U x)]
    rw [ContinuousLinearMap.norm_smulRight_apply,hBA,hsm]
    have hAG' : A x≤f x := (le_mul_of_one_le_right (hA₀ x) (hG1 x)).trans_eq (hAG x)
    have hUU : U x*‖x‖^2≤f x := by
      calc
        _ ≤ U x*G x := mul_le_mul_of_nonneg_left (by unfold G; linarith) (hU₀ x)
        _ = A x := hUG x
        _ ≤ _ := hAG'
    have hterm : (4*κ*(κ+1)*U x*‖x‖)*‖x‖ ≤ (4*κ*(κ+1))*f x := by
      calc
        _ = (4*κ*(κ+1))*(U x*‖x‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hUU (by positivity)
    exact (add_le_add (hcB.trans (mul_le_mul_of_nonneg_left hAG' (by positivity))) hterm).trans_eq (by ring)

end ChaosF.S7

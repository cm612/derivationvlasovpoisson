module
public import ChaosF.Section6.Proofs.FrozenMeanCorrectionCompare
public import ChaosF.Section6.Proofs.FrozenMeanTangentBounds
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- The integrated affine mean field is still affine. Its derivative
costs (O(R)) times the integral of the time weight; the difference
from the true field and its derivative cost (O(R^2)). -/
theorem frozen_mean_field_integral (μ : Measure ℝ)
    (E : ℝ → Pos → Pos) (hjoint : Continuous (Function.uncurry E))
    (a : ℝ → ℝ) (ha : Measurable a) (hi : Integrable a μ) (han : ∀ᵐ u ∂μ, 0≤a u)
    (A B R H : ℝ) (hA : 0≤A) (hB : 0≤B) (hR : 0≤R) (hH : 0≤H)
    (hjets : ∀ᵐ u ∂μ, ContDiff ℝ 2 (E u) ∧ ‖E u 0‖ ≤ A ∧
      ‖fderiv ℝ (E u) 0‖ ≤ B*R ∧ ∀ x, ‖iteratedFDeriv ℝ 2 (E u) x‖ ≤ H*R^2) :
    let U := ball (0:Pos) 3
    let f := fun x => ∫ u, a u • E u x ∂μ
    let g := fun x => ∫ u, a u • frozenTangent E u x ∂μ
    let L := ∫ u, a u • fderiv ℝ (E u) 0 ∂μ
    g = (fun x => (∫ u, a u • E u 0 ∂μ) + L x) ∧
    ‖L‖ ≤ B*R*(∫ u, a u ∂μ) ∧
    ∀ x∈U, DifferentiableAt ℝ f x ∧
      ‖f x-g x‖ ≤ 9*H*R^2*(∫ u, a u ∂μ) ∧
      ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ 9*H*R^2*(∫ u, a u ∂μ) := by
  let U := ball (0:Pos) 3
  let f := fun x u => a u • E u x
  let g := fun x u => a u • frozenTangent E u x
  let k := fun u => (9*H*R^2)*a u
  let A₀ := fun u => a u • E u 0
  let L₀ := fun u => a u • fderiv ℝ (E u) 0
  have hEm (x : Pos) : Measurable (fun u => E u x) :=
    hjoint.measurable.comp (measurable_id.prodMk measurable_const)
  have hDm (x : Pos) : Measurable (fun u => fderiv ℝ (E u) x) :=
    (measurable_fderiv_with_param ℝ hjoint).comp (measurable_id.prodMk measurable_const)
  have hiA : Integrable A₀ μ := by
    apply (hi.mul_const A).mono' (ha.smul (hEm 0)).aestronglyMeasurable
    filter_upwards [han,hjets] with u hn hj
    change ‖a u • E u 0‖ ≤ a u*A
    rw [norm_smul,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hj.2.1 hn
  have hiL : Integrable L₀ μ := by
    apply (hi.mul_const (B*R)).mono' (ha.smul (hDm 0)).aestronglyMeasurable
    filter_upwards [han,hjets] with u hn hj
    change ‖a u • fderiv ℝ (E u) 0‖ ≤ a u*(B*R)
    rw [norm_smul,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hj.2.2.1 hn
  have hgI (x : Pos) : Integrable (g x) μ := by
    have hh := hiA.add (hiL.apply_continuousLinearMap x)
    convert hh using 1
    funext u
    change a u • frozenTangent E u x = A₀ u+L₀ u x
    simp [frozenTangent,A₀,L₀,smul_add]
  have hg (x : Pos) : (∫ u, g x u ∂μ) = (∫ u, A₀ u ∂μ)+(∫ u, L₀ u ∂μ) x := by
    have he : (g x) = fun u => A₀ u+L₀ u x := by funext u; simp [g,frozenTangent,A₀,L₀,smul_add]
    rw [he,integral_add hiA (hiL.apply_continuousLinearMap x),←ContinuousLinearMap.integral_apply hiL x]
  have hfd (u : ℝ) (x : Pos) (hC : ContDiff ℝ 2 (E u)) :
      fderiv ℝ (f · u) x = a u • fderiv ℝ (E u) x :=
    ((hC.differentiable (by norm_num) x).hasFDerivAt.const_smul (a u)).fderiv
  have hgder (u : ℝ) (x : Pos) : fderiv ℝ (g · u) x = L₀ u :=
    (((fderiv ℝ (E u) 0).hasFDerivAt.const_add _).const_smul (a u)).fderiv
  have hCompare := frozen_correction_compare μ U isOpen_ball f g k k (hi.const_mul _) (hi.const_mul _)
    (fun x _ => hgI x) ?_ ?_ ?_ ?_
  · dsimp only
    refine ⟨funext hg,?_,?_⟩
    · refine (norm_integral_le_of_norm_le (hi.const_mul (B*R)) ?_).trans_eq (by rw [integral_const_mul])
      filter_upwards [han,hjets] with u hn hj
      change ‖a u • fderiv ℝ (E u) 0‖ ≤ (B*R)*a u
      rw [norm_smul,Real.norm_of_nonneg hn,mul_comm (B*R)]
      exact mul_le_mul_of_nonneg_left hj.2.2.1 hn
    · intro x hx
      obtain ⟨hD,hv,hd⟩ := hCompare x hx
      have hgd : DifferentiableAt ℝ (fun y => ∫ u, g y u ∂μ) x := by
        simp_rw [hg]
        exact ((∫ u, L₀ u ∂μ).hasFDerivAt.const_add _).differentiableAt
      have hfD : DifferentiableAt ℝ (fun y => ∫ u, f y u ∂μ) x := by
        convert hD.add hgd using 1
        funext y
        exact (sub_add_cancel _ _).symm
      refine ⟨hfD,hv.trans_eq (by unfold k; rw [integral_const_mul]),?_⟩
      rw [←fderiv_sub hfD hgd]
      exact hd.trans_eq (by unfold k; rw [integral_const_mul])
  · intro x _
    have hg₀ : Measurable (g x) := by
      exact ha.smul ((hEm 0).add ((ContinuousLinearMap.measurable_apply x).comp (hDm 0)))
    exact ((ha.smul (hEm x)).sub hg₀).aestronglyMeasurable
  · intro x _
    exact ((ha.smul (hDm x)).sub (ha.smul (hDm 0))).aestronglyMeasurable.congr (by
      filter_upwards [hjets] with u hu
      rw [hfd u x hu.1,hgder]
      rfl)
  · filter_upwards [hjets] with u hu x hx
    exact ⟨((hu.1.of_le (by norm_num : (1:WithTop ENat)≤2)).const_smul (a u)).contDiffAt,
      (((contDiff_const.add (fderiv ℝ (E u) 0).contDiff).const_smul (a u) : ContDiff ℝ 1 (g · u))).contDiffAt⟩
  · filter_upwards [han,hjets] with u hu hj x hx
    have hh := frozen_tangent_errors E u R H hH hj.1.contDiffOn (fun _ _ => hj.2.2.2 _) x hx
    constructor
    · change ‖a u • E u x-a u • frozenTangent E u x‖ ≤ _
      rw [←smul_sub,norm_smul,Real.norm_of_nonneg hu]
      exact (mul_le_mul_of_nonneg_left hh.1 hu).trans_eq (by unfold k; ring)
    · rw [hfd u x hj.1,hgder]
      change ‖a u • fderiv ℝ (E u) x-a u • fderiv ℝ (E u) 0‖ ≤ _
      rw [←(smul_sub (a u) (fderiv ℝ (E u) x) (fderiv ℝ (E u) 0)),norm_smul,Real.norm_of_nonneg hu]
      rw [frozen_tangent_fderiv] at hh
      have hH' : 0 ≤ H*R^2 := mul_nonneg hH (sq_nonneg R)
      have hβ : 3*H*R^2 ≤ 9*H*R^2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left (hh.2.trans hβ) hu).trans_eq (by unfold k; ring)

end ChaosF.S6

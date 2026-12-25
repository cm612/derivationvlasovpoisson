module
public import RieszChaos.ProofsB.Mid.MidN7IJJK
public import RieszChaos.ProofsB.Mid.MidScalarChordFirstRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Both ij and jk projected columns after the exact j IBP. The map
I is the first mark (identity for ij, constant for jk), and A is the
actual impulse with the other mark held fixed. Sharp C₁ D κ/N. -/
theorem mid_N7_double_j_transferred {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (I : Phase→Phase) (A : Phase→Pos) (p : Phase→Phase→ℝ) (ψ : Phase→Pos) (F : Phase→Phase→Pos)
    (hIm : Measurable I) (hAm : Measurable A) (hpm : Measurable (Function.uncurry p))
    (hψm : Measurable ψ) (hFm : Measurable (Function.uncurry F))
    {B BA S E C₁ D κ : ℝ} (hB : 0≤B) (hBA : 0≤BA) (hS : 0≤S) (hE : 0≤E)
    (hC₁ : 0≤C₁) (hD : 0≤D) (hκ : 0≤κ)
    (hpb : ∀ i j,|p i j|≤B) (hAb : ∀ x,‖A x‖≤BA)
    (hψb : ∀ j,‖ψ j‖≤S) (hFb : ∀ j m,‖F j m‖≤E)
    (hAr : ∫ x,‖A x‖ ∂μ≤C₁)
    (hpRow : ∀ i : Phase,∀ t : Pos,∫ j,|p (i.1,i.2+t) j-p i j| ∂μ≤‖t‖*D)
    (hFr : ∀ j,∫ m,‖F j m‖^2 ∂μ≤κ^2) :
    let V (q : Phase×Phase) (m : Phase) := -(p ((I q.1).1,(I q.1).2+(N:ℝ)⁻¹•A q.1) q.2-p (I q.1) q.2)*⟪ψ q.2,F q.2 m⟫_ℝ
    (∫ m,(∫ q,V q m ∂(μ.prod μ))^2 ∂μ)≤(S*κ*C₁*D/(N:ℝ))^2 := by
  intro V
  let a (x j : Phase) := |p ((I x).1,(I x).2+(N:ℝ)⁻¹•A x) j-p (I x) j|
  let F' (q : Phase×Phase) (m : Phase) := ‖ψ q.2‖*‖F q.2 m‖
  have hmap : Measurable (fun q : Phase×Phase=>(I q.1,q.2)) := (hIm.comp measurable_fst).prodMk measurable_snd
  have hmap' : Measurable (fun q : Phase×Phase=>(((I q.1).1,(I q.1).2+(N:ℝ)⁻¹•A q.1),q.2)) :=
    ((hIm.comp measurable_fst).fst.prodMk ((hIm.comp measurable_fst).snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul (hAm.comp measurable_fst)))).prodMk measurable_snd
  have hdiff : Measurable (fun q : Phase×Phase=>p ((I q.1).1,(I q.1).2+(N:ℝ)⁻¹•A q.1) q.2-p (I q.1) q.2) :=
    (hpm.comp hmap').sub (hpm.comp hmap)
  have ham : Measurable (Function.uncurry a) := hdiff.abs
  have hmapF : Measurable (fun q : (Phase×Phase)×Phase=>(q.1.2,q.2)) := measurable_fst.snd.prodMk measurable_snd
  have hFm' : Measurable (fun q : (Phase×Phase)×Phase=>F q.1.2 q.2) := hFm.comp hmapF
  have hψm' : Measurable (fun q : (Phase×Phase)×Phase=>ψ q.1.2) := hψm.comp measurable_fst.snd
  have hF'm : Measurable (Function.uncurry F') := hψm'.norm.mul hFm'.norm
  have hVm : Measurable (Function.uncurry V) := (hdiff.neg.comp measurable_fst).mul (hψm'.inner hFm')
  have haB (x j : Phase) : a x j≤2*B := (abs_sub _ _).trans (by linarith [hpb ((I x).1,(I x).2+(N:ℝ)⁻¹•A x) j,hpb (I x) j])
  have har (x : Phase) : ∫ j,a x j ∂μ≤‖A x‖*D/(N:ℝ) := by
    refine (hpRow (I x) ((N:ℝ)⁻¹•A x)).trans_eq ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹)]
    ring
  have hF'r (q : Phase×Phase) : ∫ m,F' q m^2 ∂μ≤(S*κ)^2 := by
    simp_rw [F',mul_pow,integral_const_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hψb _) 2) (hFr _) (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
  have hV (q : Phase×Phase) (m : Phase) : |V q m|≤a q.1 q.2*F' q m := by
    unfold V a F'
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  exact (mid_N7_ij_jk (μ:=μ) (ν:=μ) (ρ:=μ) a A F' V ham hAm hF'm hVm hN
    (by positivity : 0≤2*B) hBA (mul_nonneg hS hE) hC₁ hD (mul_nonneg hS hκ)
    (fun _ _=>abs_nonneg _) haB hAb hAr har
    (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun q m=>mul_le_mul (hψb q.2) (hFb q.2 m) (norm_nonneg _) hS) hF'r hV).trans_eq (by ring)
end RieszChaos.ProofsB

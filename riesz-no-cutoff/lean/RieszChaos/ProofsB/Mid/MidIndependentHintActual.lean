module
public import RieszChaos.ProofsB.Mid.MidRawBIntegrable
public import RieszChaos.ProofsB.ShgL2
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- The independently averaged shell hint has exactly the
h^(-1/2) r^d first-norm rate, and is integrable at fixed scales. -/
theorem mid_independent_hint_actual {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hd : 0 ≤ d) (hdhalf : d<1/2) (hdα : d ≤ 2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ C : ℝ,0<h₀ ∧ 0 ≤ C ∧ ∀ r h : ℝ,0<r → r ≤ h → h ≤ h₀ → ∀ s∈Icc 0 T,∀ N : ℕ,
    let V := fun X : Config N=>pairKernelAverage (fun i j=>h⁻¹*shlHint T h α χ r f Φ s i j) X
    Integrable V (productLaw f s N) ∧ (∫ X,|V X| ∂(productLaw f s N)) ≤ C*h^(-(1:ℝ)/2)*r^d := by
  obtain ⟨h₀,hh₀,C,hC,H⟩ := shl_M1_L2_thm hα.1 hα2 hd hdα hdhalf hχ hb hframe
  refine ⟨h₀,C,hh₀,hC,?_⟩
  intro r h hr hrh hh₀' s hs N V
  have hh : 0<h := hr.trans_le hrh
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure (productLaw f s N) := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  have hV := indd_bnd0 (N:=N) hα hb hframe hχ hr hh hs hC (H r h s hr hrh hh₀' hs).2.2
  let β (i j : Phase) := h⁻¹*shlHint T h α χ r f Φ s i j
  obtain ⟨Cβ,hCβ,HCβ⟩ := msh_shell_bounded hα hb hχ hr
  have hβc : Continuous (Function.uncurry β) := continuous_const.mul (indd_shlHint_continuous hα hb hframe hχ hr hs)
  have hβb (i j : Phase) : |β i j| ≤ Cβ := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=h) (C:=Cβ)
      (f:=fun u=>shellSymmetrisedKernel α χ r f (micClamp T (s+u)) (Φ (micClamp T (s+u)) s i) (Φ (micClamp T (s+u)) s j))
      (fun u _=>by rw [Real.norm_eq_abs]; exact HCβ _ (micClamp_mem hb.hT _) _ _)
    rw [sub_zero,abs_of_pos hh,Real.norm_eq_abs] at H
    unfold β
    rw [abs_mul,abs_of_pos (inv_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)
  obtain ⟨hVm,hV2⟩ := mid_pair_bounded_integrable (μ:=productLaw f s N) β hβc hCβ hβb
  refine ⟨MemLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) ((memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mpr hV2),?_⟩
  rw [show -(1:ℝ)/2=-(1/2) by ring]
  exact hV
end RieszChaos.ProofsB

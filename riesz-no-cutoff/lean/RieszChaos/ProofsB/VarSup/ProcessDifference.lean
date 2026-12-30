module

public import RieszChaos.ProofsB.VarSup.ProcessCommonBase
public import RieszChaos.ProofsB.VarSup.ProcessFieldDifference
public import RieszChaos.ProofsB.VarSup.ProcessRegSchur
public import RieszChaos.ProofsB.VarSup.FrameGenerator
public import RieszChaos.Proofs.RegKernelFamily

/-! # Kernel of a generator difference in a common frame (TeX 580–648) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal Topology

variable {α β T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem varSup_schur_sub {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K L : Phase → Phase → ℝ}
    {A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hk : IsSchurKernel μ K) (hl : IsSchurKernel μ L)
    (ha : RepresentsIntegralOperator K A) (hb : RepresentsIntegralOperator L B) :
    RepresentsIntegralOperator (fun x y => K x y - L x y) (A - B) := by
  obtain ⟨_,hr⟩ := hk.row
  obtain ⟨_,hc⟩ := hk.column
  obtain ⟨_,hr'⟩ := hl.row
  obtain ⟨_,hc'⟩ := hl.column
  intro g
  filter_upwards [ha g, hb g, pr_schur_integrable_ae hk.1 hr hc g,
    pr_schur_integrable_ae hl.1 hr' hc' g, Lp.coeFn_sub (A g) (B g)] with x h₁ h₂ i₁ i₂ h
  rw [show (A-B) g = A g - B g from rfl, h, Pi.sub_apply, h₁, h₂, ← integral_sub i₁ i₂]
  simp only [sub_mul]

private theorem kernel_section {K : ℝ → Phase → Phase → ℝ}
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2)) (s : ℝ) :
    Measurable (Function.uncurry (K s)) := by
  have hh : Measurable (fun p : Phase × Phase => (s,p)) := measurable_const.prodMk measurable_id
  exact hm.comp hh

theorem varSup_generator_difference (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hβ : IsRieszExponent β) (hab : α < β) (hχ : SmoothCutoff χ)
    (D : LinearisedPropagatorData α T f) :
    let μ := vlasovMeasure f 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ A : RegularisedBackwardData α T f χ R, A.base = D →
      ∃ (K : ℝ → Phase → Phase → ℝ) (L : ℝ≥0∞),
        Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2) ∧
        (∀ s ∈ profileTimeInterval T, VarSupUniform μ (K s) L) ∧
        (∀ s ∈ profileTimeInterval T, RepresentsIntegralOperator (K s) (D.Tfam s - A.TR s)) ∧
        ∀ s ∈ profileTimeInterval T, ∀ x y, ‖K s x y‖ₑ ≤
          ENNReal.ofReal (C * (2*R)^(β-α)) * varSupFrameKernel β T D.Φ s x y := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨C,hC,hb⟩ := varSup_force_diff hf hα hβ hab hχ
  obtain ⟨M,_,hM⟩ := varSup_frame_uniform hf D.frame hβ
  obtain ⟨N,_,hN⟩ := varSup_reg_schur hf hα hχ D.frame
  refine ⟨C,hC,?_⟩
  intro R hR A he
  let τ (s : ℝ) := max 0 (min s (T+1))
  let U := regularisedPulledBackKernel α χ R f D.Φ
  let K (s : ℝ) (x y : Phase) := pulledBackKernel α f D.Φ (τ s) x y - U (τ s) x y
  let B := C * (2*R)^(β-α)
  have hB : 0 ≤ B := by unfold B; positivity
  have hi (s : ℝ) : τ s ∈ profileTimeInterval T :=
    ⟨le_max_left _ _,max_le (by linarith [hf.hT]) (min_le_right _ _)⟩
  have hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2) := by
    have hc : Continuous (fun p : ℝ × Phase × Phase => (τ p.1,p.2)) := by unfold τ; fun_prop
    have hm' := (rk_family_cont hα hf D.frame hχ hR).comp_continuous hc
      (fun p => ⟨hi p.1,mem_univ _⟩)
    have hp := (varSupGenerator_meas hf D.frame hα).neg
    change Measurable (fun p : ℝ × Phase × Phase => -varSupGenerator α T f D.Φ p.1 p.2.1 p.2.2) at hp
    simp only [varSupGenerator,neg_neg] at hp
    exact hp.sub hm'.measurable
  have ht {s : ℝ} (hs : s ∈ profileTimeInterval T) : τ s = s := by
    unfold τ
    rw [min_eq_left hs.2,max_eq_right hs.1]
  have hk (s : ℝ) (hs : s ∈ profileTimeInterval T) (x y : Phase) :
      |K s x y| ≤ B * (1 + ‖rieszKernel β ((D.Φ s 0 x).1 - (D.Φ s 0 y).1)‖) := by
    unfold K
    rw [ht hs]
    exact hb R hR s hs _ _
  refine ⟨K, ENNReal.ofReal B * M, hm, ?_, ?_, ?_⟩
  · intro s hs
    exact hM s hs B hB (K s) (kernel_section (K := K) hm s) (hk s hs)
  · intro s hs
    have hr := A.regularisedPropagator.represents s hs
    rw [he] at hr
    unfold K
    rw [ht hs]
    exact varSup_schur_sub (D.kernel_schur s hs) (hN R hR s hs).1.schur
      (D.propagator.represents s hs) hr
  · intro s hs x y
    rw [Real.eNorm_eq_ofReal_abs,varSup_frame_norm hβ hs,← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (hk s hs x y)

end RieszChaos.ProofsB

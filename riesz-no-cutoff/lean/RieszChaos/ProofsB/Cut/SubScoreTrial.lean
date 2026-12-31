module

public import RieszChaos.ProofsB.Cut.SubAssemblyData
public import RieszChaos.ProofsB.Cut.TrialTransfer
public import RieszChaos.ProofsB.S9.A4VlasovFrame
public import RieszChaos.ProofsB.IndependentFlowSupport

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs

theorem cut_sub_score_trial {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha) (hf : StrongProfile α T f)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ D : CutTrial, cut_is_score D ∧ D.α = α ∧ D.row = scalesRowSubcritical ∧
      D.T = T ∧ D.g = f ∧ D.χ = χ ∧ D.S = S := by
  have hα2 : α ≤ 2 := hαmax.trans (by norm_num [maxSubcriticalAlpha])
  have hα : IsRieszExponent α := ⟨hα1,by linarith⟩
  obtain ⟨Φ,hΦ,hC,hclamp⟩ := cut_exists_clamped_characteristic hα hf
  let flow : IndependentVlasovFlow α T f := ⟨Φ,hΦ,hC.measurable⟩
  have hf' := hf.toBaseProfile
  have hframe := isVlasovFrame_of_characteristic hα hf' flow
  let D : CutTrial := {
    α := α
    T := T
    g := f
    F := fun _ => f
    a := fun _ => velocityScore f
    χ := χ
    row := scalesRowSubcritical
    flow := flow
    S := S
    hα := hα
    hrow := Or.inl rfl
    hd := by norm_num [scalesRowSubcritical,maxSubcriticalAlpha] at hαmax ⊢; linarith
    hχ := hχ
    hS := hS
    hT := hf.hT
    meas := fun _ _ s hs => (hf'.schwartz.contDiff s hs).continuous.measurable
    prob := fun _ _ s hs =>
      hframe.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hf') hs
    frame := hframe
    clamped := hclamp
    regime := Or.inl ⟨fun _ => rfl,hf',Or.inl ⟨hf,fun _ => rfl⟩⟩ }
  exact ⟨D,⟨hf,fun _ => rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RieszChaos.ProofsB

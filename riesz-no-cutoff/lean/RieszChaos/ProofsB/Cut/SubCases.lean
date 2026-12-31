module

public import RieszChaos.ProofsB.Cut.SubAssemble
public import RieszChaos.ProofsB.Cut.SubReady
public import RieszChaos.ProofsB.Cut.SubScoreTrial
public import RieszChaos.ProofsB.Cut.SubMiddleOrdinary
public import RieszChaos.ProofsB.Cut.CoulMixtureKernel

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs

theorem cut_sub_ordinary (D : CutTrial) (hD : cut_is_score D)
    (hr : D.row = scalesRowSubcritical) (hα : D.α ≤ maxSubcriticalAlpha)
    (h0 : cut_E0) (ha : cut_E8a) (hb : cut_E8b) (hI : cut_sub_independent_input D) :
    cut_sub_family_at D.α D.T D.F D.χ D.S := by
  have hready := cut_sub_ready_score D hD
  refine cut_sub_assemble D hready (cut_sub_small_score D hD hr h0 ha hb) ?_ hI
  refine cut_sub_middle_of_shells D hready.1 ?_ (cut_sub_middle_ordinary_shells D hD hα)
  intro N hN s hs z w
  apply cut_sub_middle_telescope D N (by omega) _ z w
  rw [hD.2.1 N]
  exact pr_spatialDensity_integrable hD.1.toBaseProfile.toC2 (profileTimeInterval_subset hs)

theorem cut_sub_mixture (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hr : D.row = scalesRowSubcritical) (h0 : cut_E0) (ha : cut_E8a) (hb : cut_E8b)
    (hready : cut_sub_ready D) (hM : cut_sub_midpoint_shells D)
    (hphys : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, cut_small D N s = cut_sub_small_kernel D N s)
    (hI : cut_sub_independent_input D) :
    cut_sub_family_at D.α D.T D.F D.χ D.S := by
  refine cut_sub_assemble D hready (cut_sub_small_stage D hr h0 ha hb hphys) ?_ hI
  refine cut_sub_middle_of_shells D hready.1 ?_ hM
  intro N hN s hs z w
  exact cut_sub_middle_telescope D N (by omega)
    (cut_coul_mix_spatial_integrable D hm N s (profileTimeInterval_subset hs)) z w

def cut_sub_mixture_trial_input : Prop :=
  ∀ {α T : ℝ} {F : ℕ → ℝ → Phase → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase},
    1 < α → α ≤ maxSubcriticalAlpha → 0 < T → CutMixture α T g Φ F →
    CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ →
    ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ S : (N : ℕ) → ℝ → Config N → Config N,
    (∀ N, IsRieszParticleFlow α (S N)) →
    ∃ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F ∧
      (∀ N, D.a N = velocityScore (D.F N)) ∧ D.α = α ∧ D.row = scalesRowSubcritical ∧
      D.T = T ∧ D.F = F ∧ D.χ = χ ∧ D.S = S

def cut_sub_mixture_analytic_input : Prop :=
  ∀ D : CutTrial, D.row = scalesRowSubcritical → D.α ≤ maxSubcriticalAlpha →
    CutMixture D.α D.T D.g D.flow.Φ D.F → (∀ N, D.a N = velocityScore (D.F N)) →
    cut_sub_ready D ∧ cut_sub_midpoint_shells D ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, cut_small D N s = cut_sub_small_kernel D N s

def cut_sub_independent_inputs : Prop :=
  ∀ D : CutTrial, D.row = scalesRowSubcritical → D.α ≤ maxSubcriticalAlpha →
    (cut_is_score D ∨ (CutMixture D.α D.T D.g D.flow.Φ D.F ∧
      ∀ N, D.a N = velocityScore (D.F N))) → cut_sub_independent_input D

theorem cut_E8d_of_sub_inputs (h0 : cut_E0) (ha : cut_E8a) (hb : cut_E8b)
    (hI : cut_sub_independent_inputs) (htrial : cut_sub_mixture_trial_input)
    (hmixed : cut_sub_mixture_analytic_input) : cut_E8d := by
  intro α T F hα1 hαmax hF χ hχ S hS
  change cut_sub_family_at α T F χ S
  rcases hF with ⟨f,hf,hF⟩ | ⟨hT,g,Φ,hm,hclamp⟩
  · obtain ⟨D,hD,hα,hr,hT,hg,hχ',hS'⟩ := cut_sub_score_trial hα1 hαmax hf χ hχ S hS
    have hmaxD : D.α ≤ maxSubcriticalAlpha := by rwa [hα]
    have H := cut_sub_ordinary D hD hr hmaxD h0 ha hb (hI D hr hmaxD (Or.inl hD))
    have hf' : D.F = F := funext fun N => (hD.2.1 N).trans (hg.trans (hF N).symm)
    rwa [hα,hT,hf',hχ',hS'] at H
  · obtain ⟨D,hD,hscore,hα,hr,hT,hF,hχ',hS'⟩ := htrial hα1 hαmax hT hm hclamp χ hχ S hS
    have hmaxD : D.α ≤ maxSubcriticalAlpha := by rwa [hα]
    obtain ⟨Hready,HM,Hphys⟩ := hmixed D hr hmaxD hD hscore
    have H := cut_sub_mixture D hD hr h0 ha hb Hready HM Hphys
      (hI D hr hmaxD (Or.inr ⟨hD,hscore⟩))
    rwa [hα,hT,hF,hχ',hS'] at H

end RieszChaos.ProofsB

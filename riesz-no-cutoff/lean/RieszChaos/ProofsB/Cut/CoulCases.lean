module

public import RieszChaos.ProofsB.Cut.CoulAssemble
public import RieszChaos.ProofsB.S9.A4VlasovFrame

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs

/-- A fixed-law Coulomb trial can be built from the clamped Vlasov
characteristic chosen for the ordinary profile. -/
theorem cut_coul_score_trial {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ D : CutTrial, cut_is_score D ∧ D.α = 2 ∧ D.row = scalesRowCoulomb ∧
      D.T = T ∧ D.g = f ∧ D.S = S := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  obtain ⟨Φ,hΦ,hC,hclamp⟩ := cut_exists_clamped_characteristic hα hf
  let flow : IndependentVlasovFlow 2 T f := ⟨Φ,hΦ,hC.measurable⟩
  have hb := hf.toBaseProfile
  have hframe := isVlasovFrame_of_characteristic hα hb flow
  let D : CutTrial := {
    α := 2
    T := T
    g := f
    F := fun _ => f
    a := fun _ => velocityScore f
    χ := χ
    row := scalesRowCoulomb
    flow := flow
    S := S
    hα := hα
    hrow := Or.inr rfl
    hd := by norm_num [scalesRowCoulomb]
    hχ := hχ
    hS := hS
    hT := hf.hT
    meas := fun _ _ s hs => (hb.schwartz.contDiff s hs).continuous.measurable
    prob := fun _ _ s hs =>
      hframe.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hb) hs
    frame := hframe
    clamped := hclamp
    regime := Or.inl ⟨fun _ => rfl,hb,Or.inl ⟨hf,fun _ => rfl⟩⟩ }
  exact ⟨D,⟨hf,fun _ => rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

def cut_coulomb_family_at (T : ℝ) (F : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc 0 T → ∀ Z, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Icc 0 T → MicroIntegrable T (F N) (S N) (P N)
        (bKernel (linearisedKernel 2 (F N))) s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Icc 0 T, microCoulombError T (F N) (S N) (P N)
          (bKernel (linearisedKernel 2 (F N))) s ≤ C * (N : ℝ)^ε

def cut_E8c_mixture : Prop := ∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ},
  0 < T → ∀ g Φ, CutMixture 2 T g Φ F →
    CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField 2 T g)) Φ →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
      cut_coulomb_family_at T F S

theorem cut_E8c_of_mixture (hc : cut_E8c_mixture) (h8a : cut_E8a) (h8b : cut_E8b) :
    cut_E8c := by
  intro T F hF S hS
  change cut_coulomb_family_at T F S
  rcases hF with ⟨f,hf,hF⟩ | ⟨hT,g,Φ,hm,hclamp⟩
  · obtain ⟨χ,hχ⟩ := exists_smoothCutoff
    obtain ⟨D,hD,hα,hr,hT,hg,hDS⟩ := cut_coul_score_trial hf χ hχ S hS
    have h := cut_coulomb_assemble D hD hα hr h8a h8b
    rw [hT,hg,hDS] at h
    have heq : F = fun _ => f := funext hF
    rw [heq]
    exact h
  · exact hc hT g Φ hm hclamp S hS

end RieszChaos.ProofsB

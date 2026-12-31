module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedStep
public import RieszChaos.ProofsB.Cut.PathField
public import CoulombCutoff.Infra.Flow.TimeDependent

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- The clamped Riesz Vlasov field is uniformly Lipschitz in the phase
variable under `SgcPath`, with a constant independent of real time. -/
lemma sgcPath_flowClamped_vlasovField_lipschitz
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f) :
    ∃ K : NNReal, ∀ t : ℝ,
      LipschitzWith K (CoulombCutoff.vlasovField
        (flowClampedRieszField α T f) t) := by
  obtain ⟨L, hL1, hL⟩ := cut_path_lipschitz (α := α) (T := T) hf
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  let K : NNReal := ⟨L, hL0⟩
  refine ⟨K, fun t => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have ht : flowClamp T t ∈ profileTimeInterval T := flowClamp_mem hf.hT t
  have hfun : CoulombCutoff.vlasovField (flowClampedRieszField α T f) t =
      RieszChaos.vlasovField α f (flowClamp T t) := by
    funext w
    simp [CoulombCutoff.vlasovField, RieszChaos.vlasovField, velocity, position,
      flowClampedRieszField]
  rw [hfun]
  exact hL (flowClamp T t) ht z z'

/-- Under `SgcPath`, a clamped time-dependent flow is unique globally: two
characteristic families with the same clamped Vlasov field coincide on all of
`ℝ × ℝ × Phase`. -/
theorem clamped_flow_unique_of_sgcPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f)
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (hΨ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Ψ) :
    Φ = Ψ := by
  obtain ⟨K, hK⟩ := sgcPath_flowClamped_vlasovField_lipschitz
    (α := α) (T := T) hf
  exact CoulombCutoff.timedepFlow_unique hK hΦ hΨ

/-- Flow-level uniqueness for two `IndependentVlasovFlow`s satisfying the
clamped-flow hypothesis. -/
theorem clamped_flow_Phi_eq_of_sgcPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f)
    (flow flow₀ : IndependentVlasovFlow α T f)
    (h : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (h₀ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow₀.Φ) :
    flow.Φ = flow₀.Φ :=
  clamped_flow_unique_of_sgcPath hf h h₀

/-- The background step identity depends on the flow only through its
characteristic family. -/
theorem m7BackgroundStepIdentity_congr_flow
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (flow flow₀ : IndependentVlasovFlow α T f) (hΦ : flow.Φ = flow₀.Φ) :
    M7BackgroundStepIdentity α T f χ row flow n s N i j Z ↔
      M7BackgroundStepIdentity α T f χ row flow₀ n s N i j Z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t k hk
      simpa only [hΦ] using h.continuous_variation t k hk
    · intro t k hk u hu
      have hv := h.velocity_eq t k hk u hu
      simp only [m7BackgroundStepDeriv, hΦ] at hv ⊢
      exact hv
    · intro t k hk u hu
      simpa only [hΦ] using h.position_eq t k hk u hu
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t k hk
      simpa only [← hΦ] using h.continuous_variation t k hk
    · intro t k hk u hu
      have hv := h.velocity_eq t k hk u hu
      simp only [m7BackgroundStepDeriv, ← hΦ] at hv ⊢
      exact hv
    · intro t k hk u hu
      simpa only [← hΦ] using h.position_eq t k hk u hu

/-- The tested step identity depends on the flow only through its
characteristic family. -/
theorem m7TestedStepIdentity_congr_flow
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (flow flow₀ : IndependentVlasovFlow α T f) (hΦ : flow.Φ = flow₀.Φ) :
    M7TestedStepIdentity α T f χ row flow n s N i j Z ↔
      M7TestedStepIdentity α T f χ row flow₀ n s N i j Z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t u hu
      simpa only [hΦ] using h.vel_eq t u hu
    · intro t u hu
      simpa only [hΦ] using h.pos_eq t u hu
    · intro t
      simpa only [hΦ] using h.deriv_int t
    · intro t
      simpa only [hΦ] using h.vel_int t
    · intro t k hk
      simpa only [hΦ] using h.coeff_int t k hk
    · intro k hk
      simpa only [hΦ] using h.ind_coeff_int k hk
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t u hu
      simpa only [← hΦ] using h.vel_eq t u hu
    · intro t u hu
      simpa only [← hΦ] using h.pos_eq t u hu
    · intro t
      simpa only [← hΦ] using h.deriv_int t
    · intro t
      simpa only [← hΦ] using h.vel_int t
    · intro t k hk
      simpa only [← hΦ] using h.coeff_int t k hk
    · intro k hk
      simpa only [← hΦ] using h.ind_coeff_int k hk

/-- The background comparison predicate depends on the flow only through its
characteristic family. -/
theorem m7BackgroundStepComparison_congr_flow
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (flow flow₀ : IndependentVlasovFlow α T f) (hΦ : flow.Φ = flow₀.Φ) :
    M7BackgroundStepComparison α T f χ row flow n s N i j Z ↔
      M7BackgroundStepComparison α T f χ row flow₀ n s N i j Z := by
  unfold M7BackgroundStepComparison M7BackgroundPairCompare
    m7BgRelPos m7BgRelVel m7IndRelPos m7IndRelVel
  rw [hΦ]

/-- The tested comparison predicate depends on the flow only through its
characteristic family. -/
theorem m7TestedStepComparison_congr_flow
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (flow flow₀ : IndependentVlasovFlow α T f) (hΦ : flow.Φ = flow₀.Φ) :
    M7TestedStepComparison α T f χ row flow n s N i j Z ↔
      M7TestedStepComparison α T f χ row flow₀ n s N i j Z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t k hk r hr
      simpa only [hΦ] using h.Mcomp t k hk r hr
    · intro t k hk r hr
      simpa only [hΦ] using h.Bhi t k hk r hr
    · intro t k hk r hr
      simpa only [hΦ] using h.Blo t k hk r hr
    · intro t k hk r hr
      simpa only [hΦ] using h.Yclose t k hk r hr
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t k hk r hr
      simpa only [← hΦ] using h.Mcomp t k hk r hr
    · intro t k hk r hr
      simpa only [← hΦ] using h.Bhi t k hk r hr
    · intro t k hk r hr
      simpa only [← hΦ] using h.Blo t k hk r hr
    · intro t k hk r hr
      simpa only [← hΦ] using h.Yclose t k hk r hr

/-- The background step inequality depends on the flow only through its
characteristic family. -/
theorem M7BackgroundSteps_congr_flow
    {c K α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (flow flow₀ : IndependentVlasovFlow α T f) (hΦ : flow.Φ = flow₀.Φ) :
    M7BackgroundSteps c K α T f χ row flow n s N i j Z ↔
      M7BackgroundSteps c K α T f χ row flow₀ n s N i j Z := by
  unfold M7BackgroundSteps
  rw [hΦ]

/-- The tested step inequality depends on the flow only through its
characteristic family. -/
theorem M7TestedSteps_congr_flow
    {c K α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (flow flow₀ : IndependentVlasovFlow α T f) (hΦ : flow.Φ = flow₀.Φ) :
    M7TestedSteps c K α T f χ row flow n s N i j Z ↔
      M7TestedSteps c K α T f χ row flow₀ n s N i j Z := by
  unfold M7TestedSteps
  rw [hΦ]

end RieszChaos.ProofsB.S11Migrate.M7

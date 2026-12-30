module

public import RieszChaos.ProofsB.EcWDiscPath
public import RieszChaos.ProofsB.EcWPath
public import RieszChaos.ProofsB.ECAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Pointwise split of the full quadratic pair average into minus the discarded and truncated
pair averages, for `s ∈ [0,t]` and `t ∈ softTimeInterval T0`. -/
lemma ecw_quad_split {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) (htT0 : t ≤ T0) (Z : Config N) :
    pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t) Z =
      - (pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z +
          pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) := by
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans htT0⟩
  have htT0mem : t ∈ softTimeInterval T0 := ⟨hs.1.trans hs.2, htT0⟩
  refine pairKernelAverage_quadratic_split D N s t Z ?_
  intro i j _
  exact ⟨exactCoulomb_quadraticIntegrableOn_discarded D hN hsT0 htT0mem (Z i) (Z j),
    exactCoulomb_quadraticIntegrableOn_truncated D hN hsT0 htT0mem (Z i) (Z j)⟩

set_option maxHeartbeats 800000 in
/-- The full quadratic pair average is interval integrable on `[0,t]` along a collision-free
path for the modified setup, for every `t ∈ (0,T]`. -/
theorem ecw_quad_pathInt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D₀ : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hf : SoftProfileCoulomb T0 f) (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {Z0 : Config N} (hZ0 : IsCollisionFree Z0) :
    IntervalIntegrable (fun s : ℝ =>
        pairKernelAverage (exactCoulombBackwardQuadraticKernel (EcS.ecsModSetup D₀) N s t)
          ((EcS.ecsModSetup D₀).S N s Z0)) volume 0 t := by
  have ht0 : 0 ≤ t := ht.1.le
  have htT0 : t ≤ T0 := ht.2.trans hT
  have hd := ecw_discPair_intInt (EcS.ecsModSetup D₀) hf hχ hT0 hT hN ht
    ((EcS.ecsModSetup D₀).S N) ((EcS.ecsModSetup D₀).flow N) hZ0
  have htr := ecw_truncQuad_intervalInt (EcS.ecsModSetup D₀) hT hN ht
    ((EcS.ecsModSetup D₀).S N) ((EcS.ecsModSetup D₀).flow N) hZ0
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0] at hd htr ⊢
  refine IntegrableOn.congr_fun (f := fun s : ℝ => -(pairKernelAverage
      (exactCoulombBackwardDiscardedQuadraticKernel (EcS.ecsModSetup D₀) N s t)
        ((EcS.ecsModSetup D₀).S N s Z0) +
      pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel (EcS.ecsModSetup D₀) N s t)
        ((EcS.ecsModSetup D₀).S N s Z0))) (hd.add htr).neg ?_ measurableSet_Ioc
  intro s hs
  exact (ecw_quad_split (EcS.ecsModSetup D₀) hN ⟨hs.1.le, hs.2⟩ htT0 _).symm

/-- Hypothesis `hQint'` of `ecv_identity_of_path_inputs` for `EcS.ecsModSetup D`. -/
theorem ecw_hQint {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hf : SoftProfileCoulomb T0 f) (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    {T : ℝ} (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable (EcS.ecsModSetup D) t N := by
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN t ht Z0 hZ0
  exact ecw_quad_pathInt D hf hχ hT0 hT hN ⟨ht.1, ht.2.trans le_rfl⟩ hZ0

end RieszChaos.ProofsB

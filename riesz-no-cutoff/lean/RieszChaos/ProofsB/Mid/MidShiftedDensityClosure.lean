module
public import RieszChaos.ProofsB.Mid.MidUniformResidualCombine
public import RieszChaos.ProofsB.Mid.MidPhysicalCertificate
public import RieszChaos.ProofsB.Mid.MidConditionalClosure
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Exact frozen lemma_mid conclusion from actual quantitative P/Z/W and
independent E1 bounds, and a single extended first-norm estimate of
the genuine shifted density. All residual integrability is now
discharged, including arbitrary flow values on collisions. -/
theorem lemma_mid_of_shifted_density {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α    ≤    2) (hdα : ∀ z∈K,(sc z).d    ≤    2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N,IsRieszParticleFlow α (S N))
    (hZ : UniformShellTimeStarBound K T
      (fun z N s=>midRawL2 f s (fun X : Config N=>
        (N:ℝ)⁻¹*midTripleSum (fun i j k=>
          shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s ((X i).1,(X i).2+(N:ℝ)⁻¹•n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ (X i) (X k)) (X j)-
          shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s (X i) (X j))))
      (fun z N=>(sc z).L N*midU (sc z) N))
    (hW : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (midPhysicalW (N:=N) α T f Φ χ (sc z) s))
      (fun z N=>midTNormScale (sc z) N))
    (hI : UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalP α T f Φ χ (sc z)) s X+
        pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+midPhysicalW α T f Φ χ (sc z) s X))
      (fun z N=>midRawResidualScale (sc z) N))
    (hD : ∀ η : ℝ,0<η→∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|)) :
    ∃ P : ℝ → (N : ℕ) → ConfigObservable N,
      (∀ z ∈ K, ∀ N s (τ : Equiv.Perm (Fin N)) Z,
        P z N s (Z ∘ τ) = P z N s Z) ∧
      (∀ z ∈ K, ∀ N, Measurable (Function.uncurry (P z N))) ∧
      (∀ z ∈ K, ∀ N, TransportDifferentiable T (S N) (P z N)) ∧
      (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s) ∧
      (∃ B : ℝ → ℕ → ℝ,
        (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
          |P z N s Z|   ≤   B z N) ∧
        ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
      UniformShellTimeStarBound K T
        (fun z N s => configL1Norm f s (P z N s))
        (fun z N => Real.sqrt ((sc z).h N) * (sc z).r N ^ (sc z).d +
          (sc z).L N * (sc z).H N) ∧
      ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
        (fun z N s => midResidualL1 T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s)
        (fun z N => (sc z).h N ^ (-(1 : ℝ) / 2) * (sc z).r N ^ (sc z).d +
          (N : ℝ) ^ (-σ) * (sc z).H N) := by
  obtain ⟨hE₂,hR⟩ := mid_physical_residual_of_density hsc hα hb.toBaseProfile hframe hχ hS hI hD
  obtain ⟨raw⟩ := mid_physical_certificate hsc hα hα2 hdα hb hframe hχ S hS hZ hW hE₂ hR
  exact lemma_mid_of_raw hb hframe K sc hsc χ S hS raw
end RieszChaos.ProofsB

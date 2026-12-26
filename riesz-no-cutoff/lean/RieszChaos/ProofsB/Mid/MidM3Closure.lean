module
public import RieszChaos.ProofsB.Mid.MidResidualM3Assembly
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- The entire exact frozen midpoint conclusion, conditional only on
the displayed analytic M3 interfaces for the actual primitive. -/
theorem lemma_mid_of_M3 {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N,IsRieszParticleFlow α (S N))
    (hM3 : MidResidualM3Data (K:=K) sc α T f Φ χ) :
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
          |P z N s Z|    ≤    B z N) ∧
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
  exact lemma_mid_of_M3_and_shifted_density hsc hα hα2 hdα hb hframe hχ S hS hM3.base
    (mid_physical_density_of_M3 hsc hα hα2 hdα hb hframe hχ hM3)
end RieszChaos.ProofsB

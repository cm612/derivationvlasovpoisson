module

public import RieszChaos.Estimates.MidDefs
public import RieszChaos.ProofsB.M3.Frozen

/-! # Headline statements of `Estimates/Mid`

The definitions and elementary lemmas are in `RieszChaos.Estimates.MidDefs`. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos

/-- Lemma 8 (`lem:mid`) of `Coulomb-subcritical-rev1.tex`, TeX 1001–1028,
in the compact-shell formulation needed for the `O(log N)` shells.

The scales depend on `z ∈ K`, with `K` compact. All scale relations and all
conclusions use one constant and one eventual threshold independent of `z`;
in particular, the residual margin `σ` is independent of `z`. The fixed-power
statement is the singleton special case. -/
theorem lemma_mid {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hf : StrongProfile α T f)
    (K : Set ℝ) (sc : ℝ → MidScales) (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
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
          |P z N s Z| ≤ B z N) ∧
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
  exact ProofsB.mthree_lemma_mid hα1 hα2 hf K sc scData hd χ hχ S hS

end RieszChaos

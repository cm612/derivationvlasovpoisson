module

public import ChaosF.Final.Proofs.AdjDefs

/-! # ADJ: existence and uniqueness of the adjoint solution from the statements J4-J6 (prefix `adj_`) -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- Existence and uniqueness of the adjoint solution, from the statements J4-J6 as hypotheses. -/
theorem adj_exists_unique_of (T pad : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (hJ4 : adj_J4Stmt T pad f Φ) (hJ5 : adj_J5Stmt T pad f Φ) (hJ6 : adj_J6Stmt T pad f Φ) :
    ∀ τ ∈ Icc 0 T, ∀ ψ : Phase → ℝ, adj_CbFour ψ →
      ∃ φ : ℝ → Phase → ℝ, adj_AdjointSolution T pad f τ ψ φ ∧
        ∀ φ' : ℝ → Phase → ℝ, adj_AdjointSolution T pad f τ ψ φ' → ∀ t ∈ Icc 0 T, φ' t = φ t := by
  intro τ hτ ψ hψ
  obtain ⟨φ, hP, hbd, hjet⟩ := hJ4 τ hτ ψ hψ
  refine ⟨φ, hJ5 τ hτ ψ hψ φ hP hbd hjet, fun φ' h' t ht => ?_⟩
  exact (hJ6 τ hτ ψ hψ φ' φ h' (hJ5 τ hτ ψ hψ φ hP hbd hjet) t ht).symm

end ChaosF.Proofs

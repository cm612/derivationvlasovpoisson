module

public import ChaosF.Final.Proofs.AdjTop
public import ChaosF.Final.Proofs.AdjSol

/-! # ADJ: existence and uniqueness of the adjoint solution, from J2. -/

@[expose] public section

namespace ChaosF.Proofs

open Set RepulsiveChaos

/-- Existence and uniqueness of the adjoint solution (J1, J3-J6 are proved; J2 is a hypothesis). -/
theorem adj_exists_unique {T pad : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T)
    (hpad : 0 < pad) (hD : adj_Data T pad f) (hΦ : ReferenceFlow T pad f Φ) (h2 : adj_J2Stmt T pad f) :
    ∀ τ ∈ Icc 0 T, ∀ ψ : Phase → ℝ, adj_CbFour ψ →
      ∃ φ : ℝ → Phase → ℝ, adj_AdjointSolution T pad f τ ψ φ ∧
        ∀ φ' : ℝ → Phase → ℝ, adj_AdjointSolution T pad f τ ψ φ' → ∀ t ∈ Icc 0 T, φ' t = φ t := by
  have h1 := adj_flow hT hpad hD hΦ
  exact adj_exists_unique_of T pad f Φ (adj_picard hT hpad hD h1 h2 (adj_int h1))
    (adj_solves hT hpad hD hΦ h1 h2) (adj_unique hpad hD hΦ h2)

end ChaosF.Proofs

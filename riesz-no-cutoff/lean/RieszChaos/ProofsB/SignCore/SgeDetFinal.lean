module

public import RieszChaos.ProofsB.SignCore.SgeDetMargin
public import RieszChaos.ProofsB.SignCore.SgeForceInput

/-! # Diagonal determinant margin for every trial -/

@[expose] public section

open Set Filter
open scoped Topology

namespace RieszChaos.ProofsB

private theorem sge_det_force_cap (D : CutTrial) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ N : ℕ, 1 ≤ N → ∃ Q : PredictionScaledForceDerivInput D.α D.χ D.row N
        (signB D.row N) 2, Q.C 2 ≤ C₂ := by
  have hd : (D.row.d : ℝ) < 1 := D.hd.trans_lt (by linarith [D.hα.one_lt])
  obtain ⟨C, hC, hQ⟩ := sge_force_input D.hα D.hχ D.row D.hrow hd D.hd
  refine ⟨C 2, hC 2, fun N hN => ?_⟩
  obtain ⟨Q, hQc⟩ := hQ hN (signB_pos' D.row hN)
    (signBPrime_le_signB_le_signH D.row D.hrow hN).2 2
  exact ⟨Q, le_of_eq (congrFun hQc 2)⟩

theorem sge_det_neighbourhood_rate_trial (D : CutTrial) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ δ δ₀ : ℝ, ∀ N₁ : ℕ,
      (∀ (p : SgmPar D r N₁), ∀ x ∈ sgmU (2 * δ) δ₀ p,
        sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀) →
      (∀ p : SgmPar D r N₁, ∀ x ∈ sgmU (2 * δ) δ₀ p, DifferentiableAt ℝ (sgmY n p) x) →
      ∃ N₀ ≥ N₁, ∃ K : ℝ, 0 ≤ K ∧
        ∀ (p : SgmPar D r N₀), ∀ x ∈ sgmU (2 * δ) δ₀ p,
          ∀ e : Fin r, |(sgqDiag (sgmA n p x) e).det - 1| ≤ K * (p.N : ℝ) ^ (-1000 : ℝ) := by
  obtain ⟨_, hC, hQ⟩ := sge_det_force_cap D
  exact sge_det_neighbourhood_rate D r hC hQ

theorem sge_det_margin_trial (D : CutTrial) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ δ δ₀ : ℝ, ∀ N₁ : ℕ,
      (∀ (p : SgmPar D r N₁), ∀ x ∈ sgmU (2 * δ) δ₀ p,
        sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀) →
      (∀ p : SgmPar D r N₁, ∀ x ∈ sgmU (2 * δ) δ₀ p, DifferentiableAt ℝ (sgmY n p) x) →
      ∃ N₀ ≥ N₁, ∀ (p : SgmPar D r N₀), ∀ x ∈ sgmU (2 * δ) δ₀ p,
        ∀ e : Fin r, |(sgqDiag (sgmA n p x) e).det - 1| ≤ 1 / 2 := by
  obtain ⟨_, hC, hQ⟩ := sge_det_force_cap D
  exact sge_det_margin D r hC hQ

#print axioms sge_det_force_cap
#print axioms sge_det_neighbourhood_rate_trial
#print axioms sge_det_margin_trial

end RieszChaos.ProofsB

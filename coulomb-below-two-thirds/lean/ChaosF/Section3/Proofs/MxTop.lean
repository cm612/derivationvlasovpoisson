module

public import ChaosF.Section3.Proofs.MxFinal
public import ChaosF.Section3.Proofs.MxClose
public import ChaosF.Section3.Proofs.MxPermA
public import ChaosF.Section3.Proofs.MxAddC
public import ChaosF.Section3.Proofs.MxCntL
public import ChaosF.Section3.Proofs.MxOcc
public import ChaosF.Section3.Proofs.MxSum
public import ChaosF.Section3.Proofs.MxInt
public import ChaosF.Section3.Proofs.MxAnnD

/-! # Part F, Section 3: `mixed_impulse`, assembly of the pieces (P14)

The remaining analytic pieces are hypotheses: the two internal force terms of the permanent test (`hB`, `hC`), the balance
of the additional test (`hE`), and the annular term from the line count (`hN`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

theorem mixed_impulse_pieces (hF : FixedStmt) (hS : SparsePartStmt)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K)
    (hCR : 1 ≤ CR) (hc₁ : 0 < c₁)
    (hB : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR → mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR → mxd_PermBStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hC : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR → mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR → mxd_PermCStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hE : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR → mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR → mxe_AddAStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hN : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR → mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR → mxd_LineStmt ζ T pad Cf cf m₀ m₁ K CR →
      mxd_AnnStmt ζ T pad Cf cf m₀ m₁ K CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        let M := fun α : ℝ => C * logScale N ^ m * (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N)
        H.mixed D .medium (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧ H.mixed D .secondary (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧
        ∀ (g : ℝ) (stop : Fin N → ℝ), IsLevel N g → cStar ≤ g → (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j) →
          (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)), ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-c₁) * sc (eB g) N) →
          (g = cStar → H.mixed D .primary stop (fun _ _ _ => True) t ≤ M (2 * cStar)) ∧
          H.mixed D .primary stop (fun u i j => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Entries.Uc N false g) t ≤ M (2 * cStar) := by
  have hsum := mxd_sum ζ T pad Cf cf m₀ m₁ K CR
  have hint := mxd_int ζ T pad Cf cf m₀ m₁ K CR
  exact mixed_impulse_of ζ hζ T pad Cf cf m₀ m₁ K CR c₁ hK hCR hc₁
    (mxd_perm_of ζ T pad Cf cf m₀ m₁ K CR (mxd_permA ζ hζ T pad Cf cf m₀ m₁ K CR hsum hint) (hB hsum hint) (hC hsum hint))
    (mxd_add_of ζ T pad Cf cf m₀ m₁ K CR (hE hsum hint) hsum (mxd_occ m₀ m₁ hF hζ hK hCR) hint hS hF hζ hK hCR)
    (hN hsum hint (mxd_line ζ T pad Cf cf m₀ m₁ K CR hζ hK hCR)) hint

end ChaosF.Proofs

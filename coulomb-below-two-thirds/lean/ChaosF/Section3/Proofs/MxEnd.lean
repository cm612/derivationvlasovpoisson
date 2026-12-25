module

public import ChaosF.Section3.Proofs.MxTop
public import ChaosF.Section3.Proofs.MxPermB
public import ChaosF.Section3.Proofs.MxPermC
public import ChaosF.Section3.Proofs.MxAddA
public import ChaosF.Section3.Proofs.MxAnnA
public import ChaosF.Section3.Proofs.MxAnnB
public import ChaosF.Section3.Proofs.MxAnnC

/-! # Part F, Section 3: `mixed_impulse` from the work bounds and the sparse part -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

theorem mixed_impulse_final (hG : Work.SignedUnif) (hFU : Work.FixedUnif) (hF : FixedStmt) (hS : SparsePartStmt)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K)
    (hCR : 1 ≤ CR) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        let M := fun α : ℝ => C * logScale N ^ m * (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N)
        H.mixed D .medium (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧ H.mixed D .secondary (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧
        ∀ (g : ℝ) (stop : Fin N → ℝ), IsLevel N g → cStar ≤ g → (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j) →
          (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)), ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-c₁) * sc (eB g) N) →
          (g = cStar → H.mixed D .primary stop (fun _ _ _ => True) t ≤ M (2 * cStar)) ∧
          H.mixed D .primary stop (fun u i j => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Entries.Uc N false g) t ≤ M (2 * cStar) :=
  mixed_impulse_pieces hF hS ζ hζ T pad Cf cf m₀ m₁ K CR c₁ hK hCR hc₁
    (fun hsum hint => mxd_PermB ζ hζ T pad Cf cf m₀ m₁ K CR hsum hint)
    (fun hsum hint => mxd_permC ζ hζ T pad Cf cf m₀ m₁ K CR hG hsum hint)
    (fun hsum hint => mxd_addA ζ hζ T pad Cf cf m₀ m₁ K CR hsum hint)
    (fun hsum hint hline => mxd_ann ζ T pad Cf cf m₀ m₁ K CR hζ hsum hint
      (mxd_annLevel ζ T pad Cf cf m₀ m₁ K CR (mxd_annA ζ T pad Cf cf m₀ m₁ K CR hζ hline)
        (mxd_annB ζ T pad Cf cf m₀ m₁ K CR hζ hG hFU hline)))

end ChaosF.Proofs

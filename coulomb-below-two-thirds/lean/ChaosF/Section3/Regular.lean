module

public import ChaosF.Section3.Proofs.RegFinal
public import ChaosF.Section3.Proofs.HistoryExists
public import ChaosF.Section3.RegularDefs

/-! # Part F, Section 3: the history of entries and the regular particles (L1708-1947; nodes F-G14, F-G15) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

/-- Every continuous path without coincidences has a history of entries (finitely many labels; each cause is a closed condition for a fixed current set).
The block must lie in the window on which the reference flow is given (`D.tf < pad`; true for large `N`, as `D.tf ≤ 2H`). -/
theorem exists_history {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hk : 0 < D.k) :
    ∃ H : Entries N, H.IsHistory D :=
  ChaosF.Proofs.exists_history_proof hN D hD hpad hk

/-- **The bounds for the regular particles** (L1766-1947), for every history: from the reference tests, the force tests and the bounded groups.  No bound on the number of entered labels
is used except in the last clause of `RegularBounds`. -/
theorem regular_bounds (T pad Cf cf : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m₀ m₁ : ℕ) (CR : ℝ), 0 < CR → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.Physical T pad f → D.m₀ = m₀ → likelihoodScale N ≤ D.k → D.k ≤ CR * likelihoodScale N →
        RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O → D.ForceTests f (CR * logScale N ^ m₁) CR →
          ∀ H : Entries N, H.IsHistory D → H.RegularBounds D f C c m :=
  ChaosF.Proofs.regular_bounds_proof T pad Cf cf

end S3

end ChaosF

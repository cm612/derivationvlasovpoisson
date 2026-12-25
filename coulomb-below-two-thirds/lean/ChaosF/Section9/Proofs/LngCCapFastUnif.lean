module

public import ChaosF.Section3.Proofs.RfRow
public import ChaosF.Section3.Proofs.RfPairs
public import ChaosF.Section3.WorkUnif
public import ChaosF.Section3.Proofs.WsAll
public import ChaosF.Section3.Proofs.WkFixedUnif
public import ChaosF.Section9.Proofs.LngCCapFast

/-! The high-speed part of weighted coverage with the work estimates discharged. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

theorem lngC_cap_fast_unif
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos)
    (z₀ : ℝ) (hz₀ : 0 < z₀) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ Q : Pm, C * logScale N ^ m ≤ Q.Lv N → ∀ M ≥ 7,
        ∀ z ∈ Icc z₀ (261/1000 + xD), ∀ U : ℝ, sc xr N / 4 ≤ U →
          logScale N ^ 4 * sc eW N ≤ U → U ≤ (N:ℝ)^5 → lngC_Tubes Q M D H t z U :=
  lngC_cap_fast_shells (rf_row_final rf_pairs_piece) ws_signed_all
    fixed_unif ζ hζ T pad Cf cf r hr z₀ hz₀

end ChaosF.Proofs

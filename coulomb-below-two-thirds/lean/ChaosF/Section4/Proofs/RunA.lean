module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section3.Proofs.GtFinal
public import ChaosF.Section3.Proofs.VisitCounts
public import ChaosF.Section3.Proofs.ListCounts
public import ChaosF.Section3.Proofs.ForestTwo
public import ChaosF.Section3.Proofs.RegFinal
public import ChaosF.Section3.Proofs.HistoryExists

/-! # Part F, Section 3 on all blocks: statements of the pieces of `run_exists` (A) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

/-- `block_conclusion` of Mixed.lean, copied verbatim (its statement without the proof); used as the hypothesis `hBC`. -/
def BlockConclusion (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) : Prop :=
  ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → γ ≤ 4 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → Entries.SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
      (D.O.card : ℝ) ≤ γ / 4 * D.k → ∀ H : Entries N, H.IsHistory D →
        ((H.before D H.len).card : ℝ) ≤ D.k ∧ H.Y D D.tf ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N)

/-- The block `l` of the run with fixed set `O`, constant `k` and minimal label count `m₀` on the path `Z`, before `te`
(the same data as `Run.block`). -/
noncomputable def blk (E : Env) {N : ℕ} (Z : ℝ → Config N) (te k : ℝ) (m₀ : ℕ) (O : Finset (Fin N)) (l : ℕ) : Block N where
  φ := E.φ
  t₀ := startOf (blockLen E.T N) l
  β := E.β
  k := k
  m₀ := m₀
  ζ := E.ζ
  O := O
  γ := fun u => Z (startOf (blockLen E.T N) l + u)
  tf := endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l

/-- Piece 2c (the two scales agree: `scBigH` and `scds` are the powers `sc eH`, `sc eds`). -/
theorem scBigH_eq (N : ℕ) : scBigH N = sc eH N ∧ scds N = sc eds N := by
  constructor <;> simp [scBigH, scds, powScale, sc, eH, eds, eta]

end ChaosF.Proofs

end

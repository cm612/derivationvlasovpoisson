module

public import RieszChaos.ProofsB.SignCore.Sgt3D

/-! # T3, the sum over the forests (prefix `sgt3`). -/

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal

namespace RieszChaos.ProofsB

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {lam : ι → Finset (Fin N)}

/-- The number of sets of `l` outer labels, weighted by `c^l`, is at most one. -/
theorem sgt3_layer {c : ℝ} (hc : 0 ≤ c) (hNc : (N : ℝ) * c ≤ 1) (l : ℕ) :
    ((Finset.univ.filter fun S : Finset (SgtOut lam) => S.card = l).card : ℝ≥0∞) *
      ENNReal.ofReal c ^ l ≤ 1 := by
  have hfil : (Finset.univ.filter fun S : Finset (SgtOut lam) => S.card = l) =
      (Finset.univ : Finset (SgtOut lam)).powersetCard l := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  have hN : Fintype.card (SgtOut lam) ≤ N := by
    have := Fintype.card_subtype_le (fun p : Fin N => ∀ e, p ∉ lam e)
    simpa using this
  have hle : (Finset.univ.filter fun S : Finset (SgtOut lam) => S.card = l).card ≤ N ^ l := by
    rw [hfil, Finset.card_powersetCard, Finset.card_univ]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hN l)
  have hle' : ((Finset.univ.filter fun S : Finset (SgtOut lam) => S.card = l).card : ℝ≥0∞) ≤
      ((N ^ l : ℕ) : ℝ≥0∞) := Nat.cast_le.2 hle
  have hpow : ((N ^ l : ℕ) : ℝ≥0∞) * ENNReal.ofReal c ^ l ≤ 1 := by
    have h1 : ((N ^ l : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) ^ l) := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg N), ENNReal.ofReal_natCast, Nat.cast_pow]
    rw [h1, ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (by positivity) hNc)
  calc ((Finset.univ.filter fun S : Finset (SgtOut lam) => S.card = l).card : ℝ≥0∞) *
        ENNReal.ofReal c ^ l ≤ ((N ^ l : ℕ) : ℝ≥0∞) * ENNReal.ofReal c ^ l := by
        gcongr
    _ ≤ 1 := hpow

/-- Summed over the outer-label sets of size at most `K`, the weights `c^|S|` add up to `K + 1`. -/
theorem sgt3_layer_sum {c : ℝ} (hc : 0 ≤ c) (hNc : (N : ℝ) * c ≤ 1) (K : ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card ≤ K),
      ENNReal.ofReal c ^ S.card ≤ (K : ℝ≥0∞) + 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (K + 1))]
  · calc _ ≤ ∑ l ∈ Finset.range (K + 1), (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.1 hS).2])]
          rw [Finset.sum_const, nsmul_eq_mul]
          have hsub : (Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card ≤ K)).filter
              (fun S => S.card = l) ⊆ Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card = l) :=
            fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2⟩
          have hcle : (((Finset.univ.filter (fun S : Finset (SgtOut lam) => S.card ≤ K)).filter
              (fun S => S.card = l)).card : ℝ≥0∞) ≤
              ((Finset.univ.filter fun S : Finset (SgtOut lam) => S.card = l).card : ℝ≥0∞) :=
            Nat.cast_le.2 (Finset.card_le_card hsub)
          calc _ ≤ ((Finset.univ.filter fun S : Finset (SgtOut lam) => S.card = l).card : ℝ≥0∞) *
                ENNReal.ofReal c ^ l := by gcongr
            _ ≤ 1 := sgt3_layer hc hNc l
        _ = (K : ℝ≥0∞) + 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  · intro S hS
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hS).2)

end RieszChaos.ProofsB

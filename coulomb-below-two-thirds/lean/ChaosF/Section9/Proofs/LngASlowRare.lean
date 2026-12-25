module

public import ChaosF.Section9.Proofs.LngASlowTree
public import ChaosF.Section9.Proofs.LngALaunchRare
public import ChaosF.Section9.Proofs.LngALaunchMean

/-! # Part F, Section 9: covering rare slow-contact trees -/

@[expose] public section

namespace ChaosF.Proofs

open S3 MeasureTheory Set
open scoped ENNReal

lemma lngA_slow_rare (a C : ℝ) (ha : 0 < a) (hC : 0 < C) (d : ℕ)
    (hd : 2 ≤ (d : ℝ) * (1 / 40)) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (ν : Measure Phase) [IsProbabilityMeasure ν] (R : Set (Phase × Phase)), MeasurableSet R →
      (∀ z, ν {y | (z, y) ∈ R} ≤ ENNReal.ofReal (C * sc (-1 - 1 / 40) N)) →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi (fun _ : Fin N => ν)) G ∧
        ∀ Z ∈ G, ∃ U : Finset (Fin N), (U.card : ℝ) ≤ Ca * likelihoodScale N ∧
          ∀ e : Fin (d + 1) ↪ Fin N, (fun j => Z (e j)) ∈ lngA_stree R d → ∃ j, e j ∈ U := by
  let C' := (d.factorial : ℝ) * C ^ d
  have hC' : 0 < C' := mul_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos hC _)
  obtain ⟨Ca, hCa, N₀, hrare⟩ := lngA_launch_rare a C' ha hC' d
  refine ⟨Ca, hCa, N₀, ?_⟩
  intro N hN₀ hN ν hν R hR hb
  apply hrare N hN₀ hN ν (lngA_stree R d)
  have hb0 : 0 ≤ C * sc (-1 - 1 / 40) N := by unfold sc; positivity
  have hmass := lngA_stree_mean ν R hR _ hb d
  rw [← ENNReal.ofReal_pow hb0, ← ENNReal.ofReal_natCast d.factorial,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg d.factorial)] at hmass
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 _))] at hreal
  calc
    _ ≤ (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (d + 1) *
        ((d.factorial : ℝ) * (C * sc (-1 - 1 / 40) N) ^ d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal (by positivity)) (by positivity)
    _ = (d.factorial : ℝ) * ((N : ℝ) ^ (1 : ℝ) *
        ((N : ℝ) ^ (d + 1) * (C * sc (-1 - 1 / 40) N) ^ d)) := by ring
    _ ≤ C' := mul_le_mul_of_nonneg_left (lngA_chain_power N d hN (1 / 40) C hC hd) (Nat.cast_nonneg _)

end ChaosF.Proofs

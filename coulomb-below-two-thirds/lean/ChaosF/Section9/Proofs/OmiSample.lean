module

public import ChaosF.Section9.Proofs.OmiAbsRows
public import ChaosF.Section9.Proofs.OmiTransfer

/-! # Uniform sharp exterior tests stable under short physical motion -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical

theorem omi_sample (Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {pad : ℝ} {E : Env}, E.Good pad Cf cf →
      ∀ {N : ℕ}, N₀ ≤ N → 2 ≤ N → ∀ d D : ℝ, 0 < d → 4 * charge N ^ 5 ≤ d →
      E.ε N ≤ d / 16 → 2 * d ≤ D → D ≤ 1 → d ^ 3 ≤ likelihoodScale N * charge N →
      likelihoodScale N * charge N / d ^ 2 ≤ 1 → ∀ s ∈ Icc 0 E.T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f s N) G ∧
        ∀ X ∈ G, ∀ Y : Config N, (∀ i, ‖(Y i).1 - (X i).1‖ ≤ charge N ^ 5) →
          ∀ (i : Fin N) (S : Finset (Fin N)),
          (∀ j ∈ S, j ≠ i ∧ d ≤ ‖(Y i).1 - (Y j).1‖) →
          let V := ∑ j ∈ S, charge N * ‖E.K N ((Y i).1 - (Y j).1)‖
          V ≤ C ∧ ((∀ j ∈ S, ‖(Y i).1 - (Y j).1‖ ≤ D / 6) →
            V ≤ C * (D + likelihoodScale N * charge N / d ^ 2)) := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  obtain ⟨C, hC, hrows⟩ := omi_abs_rows χ hχ Cf cf a ha
  obtain ⟨N₀, hN₀⟩ := out_far_threshold
  refine ⟨4 * C, by positivity, N₀, ?_⟩
  intro pad E hE N hN' hN d D hd hm hεd hdD hD1 hdpq hX s hs
  have hs' : s ∈ paddedWindow E.T pad :=
    ⟨by linarith [hs.1, hE.data.pad_pos], by linarith [hs.2, hE.data.pad_pos]⟩
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by linarith) _
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn (by norm_num [eta])
  obtain ⟨G, hG, hg⟩ := hrows hE.data hs' hE.cut hε hd hdD hD1 hN hp hdpq hX (hN₀ N hN' hN).1
  refine ⟨G, hG, ?_⟩
  intro X hx Y hY i S hS
  obtain ⟨hb, hu⟩ := omi_transfer hχ hE.cut hε hεd hdD hm hY i S hS
  obtain ⟨h₁, h₂⟩ := hg X hx i
  refine ⟨hb.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)), fun hfar => ?_⟩
  rw [mul_assoc]
  exact (hu hfar).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))

lemma omi_integral {t₁ t₂ C M δ : ℝ} (ht : t₁ ≤ t₂) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (F : ℝ → ℝ) (hF : ∀ u ∈ Icc t₁ t₂, F u ≤ C * M) :
    (∫ u in t₁..t₂, F u) ≤ C * (t₂ - t₁ + δ) * M := by
  have hlen := sub_nonneg.mpr ht
  by_cases hi : IntervalIntegrable F volume t₁ t₂
  · calc
      _ ≤ ∫ _u in t₁..t₂, C * M := intervalIntegral.integral_mono_on ht hi intervalIntegrable_const hF
      _ = C * (t₂ - t₁) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) hC) hM
  · rw [intervalIntegral.integral_undef hi]
    positivity

end ChaosF.Proofs

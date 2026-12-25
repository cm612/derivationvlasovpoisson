module

public import ChaosF.Section7.Proofs.OutAffineSplit

/-! # The collection of separated intervals above the lower band -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

theorem out_affine_high {n : ℕ} {a b d D M : ℝ} (X : ℝ → Fin n → Pos)
    (p : Fin 6 → Fin n → ℝ → ℝ) (f : ℝ → ℝ) (hd : 0 < d)
    (hD : 4 * (n + 1 : ℝ) * d ≤ D) (hab : a ≤ b) (hM : 3 ≤ M)
    (h : ∀ j, out_affine_RankData a b (p j))
    (hf : ContinuousOn f (Icc a b)) (hc : ConvexOn ℝ (Icc a b) f)
    (hu : ∀ t ∈ Icc a b, f t ≤ M * D)
    (hp : ∀ R ≥ D, ∀ t ∈ Icc a b, f t ∈ Icc R (2 * R) →
      (∀ j, ∃ i, p j i t ≤ R / 2) ∧ (∃ j i, R ≤ p j i t) ∧
      (∀ j i, |p j i t| ≤ 7 * R) ∧ ∀ j i k, p j i t - p j k t ≤ ‖X t i - X t k‖) :
    ∃ S : Finset (ℝ × ℝ), (S.card : ℝ) ≤ 12 * Real.log M * out_affine_steps n ∧
      (∀ z ∈ S, a ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ b ∧ out_affine_Sep X d z.1 z.2) ∧
      ∀ t ∈ Icc a b, D ≤ f t → ∃ z ∈ S, t ∈ Icc z.1 z.2 := by
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨B, hB, hb, hcov⟩ := out_affine_dyadic hab hd' hM f hf hc hu
  have bands (u : ℝ × ℝ × ℝ) (hum : u ∈ B) :
      ∃ S : Finset (ℝ × ℝ), S.card ≤ out_affine_steps n ∧
        (∀ z ∈ S, a ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ b ∧ out_affine_Sep X d z.1 z.2) ∧
        ∀ t ∈ Icc u.1 u.2.1, ∃ z ∈ S, t ∈ Icc z.1 z.2 := by
    obtain ⟨hl, hle, hr, hR, hv⟩ := hb u hum
    have hsub : Icc u.1 u.2.1 ⊆ Icc a b := Icc_subset_Icc hl hr
    have hlocal := fun t ht => hp _ hR t (hsub ht) (hv t ht)
    obtain ⟨S, hs, hm, hct⟩ := out_affine_split X p hd (hD.trans hR) hle hsub h
      (fun t ht => (hlocal t ht).1) (fun t ht => (hlocal t ht).2.1)
      (fun t ht => (hlocal t ht).2.2.1) (fun t ht => (hlocal t ht).2.2.2)
    refine ⟨S, hs, ?_, hct⟩
    intro z hz
    obtain ⟨hl', hle', hr', hsep⟩ := hm z hz
    exact ⟨hl.trans hl', hle', hr'.trans hr, hsep⟩
  choose! S hs hm hct using bands
  refine ⟨B.biUnion S, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ u ∈ B, ((S u).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := B) (t := S))
      _ ≤ ∑ _u ∈ B, (out_affine_steps n : ℝ) :=
        Finset.sum_le_sum fun u hu => Nat.cast_le.mpr (hs u hu)
      _ = (B.card : ℝ) * out_affine_steps n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
  · intro z hz
    obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
    exact hm u hu z hzu
  · intro t ht hdt
    obtain ⟨u, hu, htu⟩ := hcov t ht hdt
    obtain ⟨z, hz, htz⟩ := hct u hu t htu
    exact ⟨z, Finset.mem_biUnion.mpr ⟨u, hu, hz⟩, htz⟩

end ChaosF.Proofs

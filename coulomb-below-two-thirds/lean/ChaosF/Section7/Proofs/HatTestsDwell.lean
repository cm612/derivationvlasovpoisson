module

public import ChaosF.Section7.Proofs.SignedSuffixDwell

/-! # Suffix occupation with the added displacement frozen at the endpoint -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- A visit at the right endpoint is charged the same forward occupation
as any other visit. The base path is continued and only the added shift
is frozen. In particular no derivative across the clamp is needed. -/
theorem hat_tests_suffix_dwell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V Q : ℝ → E) (a b δ U W R : ℝ) (hδ : 0 ≤ δ)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hR : (U + W) * δ ≤ R)
    (hX : ∀ t ∈ Icc a (b + δ), HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a (b + δ), ‖V t‖ ≤ U)
    (hQ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖Q t - Q s‖ ≤ W * |t - s|)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hhit : ‖X t₀ + Q t₀‖ ≤ R) :
    ENNReal.ofReal δ ≤ volume {t ∈ Icc a (b + δ) | ‖X t + Q (min t b)‖ ≤ 2 * R} := by
  have hcover : Icc t₀ (t₀ + δ) ⊆
      {t ∈ Icc a (b + δ) | ‖X t + Q (min t b)‖ ≤ 2 * R} := by
    intro t ht
    have ht₀' : t₀ ∈ Icc a (b + δ) := ⟨ht₀.1, by linarith [ht₀.2]⟩
    have ht' : t ∈ Icc a (b + δ) := ⟨ht₀.1.trans ht.1, by linarith [ht.2, ht₀.2]⟩
    have hm₀ : t₀ ≤ min t b := le_min ht.1 ht₀.2
    have hm : min t b ∈ Icc a b := ⟨ht₀.1.trans hm₀, min_le_right _ _⟩
    have hx : ‖X t - X t₀‖ ≤ U * (t - t₀) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := X) (f' := V) (s := Icc a (b + δ))
          (fun u hu => (hX u hu).hasDerivWithinAt) hV (convex_Icc _ _) ht₀' ht'
    have hq := hQ t₀ ht₀ (min t b) hm
    rw [abs_of_nonneg (sub_nonneg.mpr hm₀)] at hq
    have hqm := hq.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (min_le_left t b) t₀) hW)
    have he : X t + Q (min t b) = (X t - X t₀) + (Q (min t b) - Q t₀) + (X t₀ + Q t₀) := by
      abel
    refine ⟨ht', ?_⟩
    rw [he]
    calc
      _ ≤ ‖X t - X t₀‖ + ‖Q (min t b) - Q t₀‖ + ‖X t₀ + Q t₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ U * (t - t₀) + W * (t - t₀) + R := add_le_add (add_le_add hx hqm) hhit
      _ = (U + W) * (t - t₀) + R := by ring
      _ ≤ 2 * R := by
        have hh := (mul_le_mul_of_nonneg_left (show t - t₀ ≤ δ by linarith [ht.2])
          (add_nonneg hU hW)).trans hR
        linarith
  calc
    _ = volume (Icc t₀ (t₀ + δ)) := by rw [Real.volume_Icc]; congr 1; ring
    _ ≤ _ := measure_mono hcover

end ChaosF.Proofs

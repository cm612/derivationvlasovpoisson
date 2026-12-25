module

public import ChaosF.Section7.Proofs.PthDirectPoint

/-! # Bounding the direct impulse by its supremum over visits -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

private lemma pth_direct_image_bdd (a b c q : ℝ) (hab : a ≤ b) (hq : 0 ≤ q)
    (f : ℝ → ℝ) (hf : ∀ u, 0 ≤ f u) (S : Set ℝ) (hS : S ⊆ Iic c) :
    BddAbove (insert 0 ((fun t => q * ∫ u in a..b, (t - u) * f u) '' S)) := by
  let g := fun t : ℝ => fun u : ℝ => (t - u) * f u
  change BddAbove (insert 0 ((fun t => q * ∫ u in a..b, g t u) '' S))
  by_cases hi : IntervalIntegrable f volume a b
  · have hg (t : ℝ) : IntervalIntegrable (g t) volume a b :=
      hi.continuousOn_mul (continuousOn_const.sub continuousOn_id)
    refine ⟨max 0 (q * ∫ u in a..b, g c u), ?_⟩
    rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact le_max_left _ _
    · refine (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hab (hg t) (hg c) fun u _ => ?_) hq).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hS ht) _) (hf u)
  · by_cases hex : ∃ t, IntervalIntegrable (g t) volume a b
    · obtain ⟨t₀, ht₀⟩ := hex
      have hnot (t : ℝ) (hne : t ≠ t₀) : ¬ IntervalIntegrable (g t) volume a b := by
        intro ht
        apply hi
        have he : (fun u => (t - t₀)⁻¹ * (g t u - g t₀ u)) = f := by
          funext u
          rw [show g t u - g t₀ u = (t - t₀) * f u by dsimp only [g]; ring,
            ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
        rw [← he]
        exact (ht.sub ht₀).const_mul _
      refine ⟨max 0 (q * ∫ u in a..b, g t₀ u), ?_⟩
      rintro x (rfl | ⟨t, _, rfl⟩)
      · exact le_max_left _ _
      · rcases eq_or_ne t t₀ with rfl | hne
        · exact le_max_right _ _
        · simp only [intervalIntegral.integral_undef (hnot t hne), mul_zero]
          exact le_max_left _ _
    · refine ⟨0, ?_⟩
      rintro x (rfl | ⟨t, _, rfl⟩)
      · exact le_rfl
      · simp only [intervalIntegral.integral_undef (fun ht => hex ⟨t, ht⟩), mul_zero]; exact le_rfl

theorem pth_compare_direct {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (b : Bool) (κ z : ℝ) (i j : Fin N)
    (hab : L.I.a ≤ L.I.b) (_hZ : F.E.Solution Z) :
    0 ≤ pth_direct_sup F L Z U b κ z i j ∧
      ∀ t ∈ Icc L.I.b L.T', ‖yv F L Z U b i j t‖ ≤ κ * z →
        dirImp F L Z i j t ≤ pth_direct_sup F L Z U b κ z i j := by
  let S := {t ∈ Icc L.I.b L.T' | ‖yv F L Z U b i j t‖ ≤ κ * z}
  have hbd : BddAbove (insert 0 ((fun t => dirImp F L Z i j t) '' S)) :=
    pth_direct_image_bdd L.I.a L.I.b L.T' (charge N) hab (by unfold charge; positivity)
      (fun u => ‖F.E.K N ((Z u i).1 - (Z u j).1)‖) (fun _ => norm_nonneg _) S (fun _ ht => ht.1.2)
  exact ⟨le_csSup hbd (mem_insert _ _), fun t ht hm =>
    le_csSup hbd (mem_insert_of_mem _ ⟨t, ⟨ht, hm⟩, rfl⟩)⟩

end ChaosF.Proofs

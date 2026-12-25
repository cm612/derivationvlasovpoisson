module

public import ChaosF.Section9.Proofs.LngBExtCover

/-! # Part F, Section 9: integration of the old block selected by the floor (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

private lemma lngB_ext_floor_le {H te : ℝ} (hH : 0 < H) {l : ℕ} (hl : l < nSteps H te) :
    startOf H l ≤ endOf H te l := by
  have ht : (l : ℝ) * H < te := (lt_div_iff₀ hH).mp (Nat.lt_ceil.mp hl)
  apply le_min _ ht.le
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH.le

private lemma lngB_ext_floor_eq {H te u : ℝ} (hH : 0 < H) {l : ℕ}
    (hu : u ∈ Ioo (startOf H l) (endOf H te l)) : ⌊u / H⌋₊ = l := by
  have hu0 : 0 ≤ u := (mul_nonneg (Nat.cast_nonneg l) hH.le).trans hu.1.le
  refine (Nat.floor_eq_iff (div_nonneg hu0 hH.le)).mpr ⟨(le_div_iff₀ hH).mpr hu.1.le, ?_⟩
  exact (div_lt_iff₀ hH).mpr (hu.2.trans_le (min_le_left _ _))

theorem lngB_ext_floor_integrable (H te : ℝ) (hH : 0 < H) (hte : 0 ≤ te)
    (F : ℕ → ℝ → ℝ)
    (hi : ∀ l < nSteps H te, IntervalIntegrable (F l) volume (startOf H l) (endOf H te l)) :
    IntervalIntegrable (fun u => F ⌊u / H⌋₊ u) volume 0 te := by
  let σ := fun l : ℕ => min (startOf H l) te
  have hσ₀ : σ 0 = 0 := by simp [σ, startOf, hte]
  have hσn : σ (nSteps H te) = te :=
    min_eq_right ((div_le_iff₀ hH).mp (Nat.le_ceil (te / H)))
  have hstep (l : ℕ) (hl : l < nSteps H te) : IntervalIntegrable
      (fun u => F ⌊u / H⌋₊ u) volume (σ l) (σ (l + 1)) := by
    have hstart : σ l = startOf H l :=
      min_eq_left ((lt_div_iff₀ hH).mp (Nat.lt_ceil.mp hl)).le
    have hend : σ (l + 1) = endOf H te l := by
      simp only [σ, startOf, endOf, Nat.cast_add, Nat.cast_one]
    rw [hstart, hend]
    refine (hi l hl).congr_uIoo ?_
    rw [uIoo_of_le (lngB_ext_floor_le hH hl)]
    intro u hu
    dsimp only
    rw [lngB_ext_floor_eq hH hu]
  simpa only [hσ₀, hσn] using IntervalIntegrable.trans_iterate hstep

theorem lngB_ext_floor (H te C : ℝ) (hH : 0 < H) (hte : 0 ≤ te) (hC : 0 ≤ C)
    (F : ℕ → ℝ → ℝ) (hf : ∀ l u, 0 ≤ F l u)
    (hi : ∀ l < nSteps H te, IntervalIntegrable (F l) volume (startOf H l) (endOf H te l))
    (hb : ∀ l < nSteps H te, (∫ u in startOf H l..endOf H te l, F l u) ≤ C * H) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ te →
      (∫ u in a..b, F ⌊u / H⌋₊ u) ≤ C * (b - a + 2 * H) := by
  intro a b ha hab hbt
  refine lngB_ext_cover H te a b C hH hC ha hab hbt (fun u => F ⌊u / H⌋₊ u)
    (fun u _ => hf _ u) (lngB_ext_floor_integrable H te hH hte F hi) ?_
  intro l hl
  refine (intervalIntegral.integral_congr_Ioo_of_le (lngB_ext_floor_le hH hl) ?_).le.trans (hb l hl)
  intro u hu
  dsimp only
  rw [lngB_ext_floor_eq hH hu]

#print axioms lngB_ext_floor_integrable
#print axioms lngB_ext_floor

end ChaosF.Proofs

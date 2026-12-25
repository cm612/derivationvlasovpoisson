module

public import ChaosF.Section7.OuterDefs
public import Mathlib.Tactic.Module

/-! # Replacing an approximating line by the endpoint chord -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The chord interpolates the endpoint errors from any affine path. -/
lemma out_affine_chord_error (x : ℝ → Pos) (y w : Pos) {a b : ℝ}
    (hab : a < b) (t : ℝ) :
    let θ := (t - a) / (b - a)
    (x a + (t - a) • ((b - a)⁻¹ • (x b - x a))) - (y + (t - a) • w) =
      (1 - θ) • (x a - y) + θ • (x b - (y + (b - a) • w)) := by
  dsimp only
  match_scalars <;> field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring

/-- An affine approximant can be replaced by the chord with at most twice the
error, and with speed bounded by a true speed on the interval. -/
theorem out_affine_segment (x v : ℝ → Pos) (a b D : ℝ) (hab : a ≤ b) (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (y w : Pos)
    (h : ∀ t ∈ Icc a b, ‖x t - (y + (t - a) • w)‖ ≤ D) :
    ∃ σ : Seg, σ.lo = a ∧ σ.hi = b ∧ (∀ t ∈ Icc a b, σ.Near (2 * D) t (x t)) ∧
      ∃ t ∈ Icc a b, ‖σ.v‖ ≤ ‖v t‖ := by
  rcases hab.eq_or_lt with rfl | hab'
  · refine ⟨⟨x a, 0, a, a⟩, rfl, rfl, ?_, a, ⟨le_rfl, le_rfl⟩, ?_⟩
    · intro t ht
      have he : t = a := le_antisymm ht.2 ht.1
      subst t
      simp [Seg.Near, hD]
    · change ‖(0 : Pos)‖ ≤ ‖v a‖
      simpa only [norm_zero] using norm_nonneg (v a)
  · let u := (b - a)⁻¹ • (x b - x a)
    let σ : Seg := ⟨x a, u, a, b⟩
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab'.le
    have hb : b ∈ Icc a b := right_mem_Icc.mpr hab'.le
    have hlen : 0 < b - a := sub_pos.mpr hab'
    refine ⟨σ, rfl, rfl, ?_, ?_⟩
    · intro t ht
      refine ⟨ht, ?_⟩
      let θ := (t - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hlen.le
      have hθ1 : θ ≤ 1 := (div_le_one hlen).mpr (sub_le_sub_right ht.2 _)
      have hA : ‖x a - y‖ ≤ D := by simpa only [sub_self, zero_smul, add_zero] using h a ha
      have he : ‖(x a + (t - a) • u) - (y + (t - a) • w)‖ ≤ D := by
        rw [out_affine_chord_error x y w hab' t]
        change ‖(1 - θ) • (x a - y) + θ • (x b - (y + (b - a) • w))‖ ≤ D
        calc
          _ ≤ ‖(1 - θ) • (x a - y)‖ + ‖θ • (x b - (y + (b - a) • w))‖ := norm_add_le _ _
          _ ≤ (1 - θ) * D + θ * D := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
              Real.norm_of_nonneg hθ0]
            exact add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hθ1))
              (mul_le_mul_of_nonneg_left (h b hb) hθ0)
          _ = D := by ring
      change ‖x t - (x a + (t - a) • u)‖ ≤ 2 * D
      calc
        _ ≤ ‖x t - (y + (t - a) • w)‖ + ‖(y + (t - a) • w) - (x a + (t - a) • u)‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (x t - (y + (t - a) • w)) ((y + (t - a) • w) - (x a + (t - a) • u))
        _ ≤ D + D := by rw [norm_sub_rev (y + (t - a) • w)]; exact add_le_add (h t ht) he
        _ = _ := (two_mul D).symm
    · obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩ hv.norm
      refine ⟨t, ht, ?_⟩
      have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd (fun s hs => hmax hs) ha hb
      rw [Real.norm_of_nonneg hlen.le] at hm
      change ‖u‖ ≤ ‖v t‖
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlen.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hlen).mpr hm

end ChaosF.Proofs

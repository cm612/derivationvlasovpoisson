module

public import ChaosF.Section4.Proofs.PrcPairA

/-! # Part F, Section 4: deterministic core of the pair bound (P1, helper)

For a difference `X t` of two characteristics on `[a,b]` (position and velocity components),
whose velocity has derivative bounded by `Cf` times the position, a bound `‖r(s₀)‖ ≤ r` at one
time and `‖v(t₀)‖ ≤ u` at another time give a uniform velocity bound `2u` on `[a,b]` and a
Lipschitz bound `2u` for the position. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

theorem prc_core (X : ℝ → Phase) (G : ℝ → Pos) (a b h Cf r u s₀ t₀ : ℝ)
    (hab : a ≤ b) (hlen : b - a ≤ h) (hX : ContinuousOn X (Icc a b))
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => (X t).1) (X t).2 (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => (X t).2) (G t) (Icc a b) t)
    (hG : ∀ t ∈ Icc a b, ‖G t‖ ≤ Cf * ‖(X t).1‖)
    (hCf : 0 ≤ Cf) (hh : 0 < h) (hh1 : h ≤ 1)
    (hsmall : Cf * h ≤ 1 / 16) (hsmall2 : Cf * h ^ 2 ≤ 1 / 16)
    (hs₀ : s₀ ∈ Icc a b) (hr : ‖(X s₀).1‖ ≤ r) (hr0 : 0 ≤ r) (hrh : r ≤ h * u)
    (ht₀ : t₀ ∈ Icc a b) (hu : ‖(X t₀).2‖ ≤ u) :
    (∀ t ∈ Icc a b, ‖(X t).2‖ ≤ 2 * u) ∧
    (∀ t ∈ Icc a b, ‖(X t).1 - (X s₀).1‖ ≤ 2 * u * |t - s₀|) := by
  have hu0 : 0 ≤ u := by nlinarith
  have hV : ContinuousOn (fun t => ‖(X t).2‖) (Icc a b) :=
    (continuous_snd.comp_continuousOn hX).norm
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hV
  set V := ‖(X t₁).2‖ with hVdef
  have hV0 : 0 ≤ V := norm_nonneg _
  have hVb : ∀ t ∈ Icc a b, ‖(X t).2‖ ≤ V := fun t ht => hmax ht
  -- position bound in terms of the velocity maximum
  have hpos : ∀ t ∈ Icc a b, ‖(X t).1 - (X s₀).1‖ ≤ V * |t - s₀| := by
    intro t ht
    have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (X t).1) (f' := fun t => (X t).2) (C := V)
      (fun x hx => hP x hx) (fun x hx => hVb x hx) hs₀ ht
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hY : ∀ t ∈ Icc a b, ‖(X t).1‖ ≤ r + V * h := by
    intro t ht
    have h1 := hpos t ht
    have h2 : |t - s₀| ≤ h := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2, hs₀.1, hs₀.2]
    have h3 : V * |t - s₀| ≤ V * h := mul_le_mul_of_nonneg_left h2 hV0
    have h4 := norm_sub_norm_le (X t).1 (X s₀).1
    linarith
  -- velocity difference between the maximiser and the start point
  have hvel : ‖(X t₁).2 - (X t₀).2‖ ≤ Cf * (r + V * h) * h := by
    have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (X t).2) (f' := G) (C := Cf * (r + V * h))
      (fun x hx => hW x hx)
      (fun x hx => (hG x hx).trans (mul_le_mul_of_nonneg_left (hY x hx) hCf)) ht₀ ht₁
    have hd : ‖t₁ - t₀‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht₁.1, ht₁.2, ht₀.1, ht₀.2]
    have h2 : Cf * (r + V * h) * ‖t₁ - t₀‖ ≤ Cf * (r + V * h) * h :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hCf (by nlinarith))
    exact h1.trans h2
  have h4 := norm_sub_norm_le (X t₁).2 (X t₀).2
  have hA : Cf * (r + V * h) * h = (Cf * h) * r + (Cf * h ^ 2) * V := by ring
  have hB : (Cf * h) * r ≤ (1 / 16) * r := mul_le_mul_of_nonneg_right hsmall hr0
  have hC : (Cf * h ^ 2) * V ≤ (1 / 16) * V := mul_le_mul_of_nonneg_right hsmall2 hV0
  have hD : r ≤ u := le_trans hrh (mul_le_of_le_one_left hu0 hh1)
  have hVle : V ≤ 17 / 15 * u := by linarith
  have hV2 : V ≤ 2 * u := by linarith
  refine ⟨fun t ht => (hVb t ht).trans hV2, fun t ht => ?_⟩
  exact (hpos t ht).trans (mul_le_mul_of_nonneg_right hV2 (abs_nonneg _))

end ChaosF.Proofs

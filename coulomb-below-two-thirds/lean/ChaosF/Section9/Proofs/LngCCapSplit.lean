module

public import ChaosF.Section9.Proofs.LngCCapAppend

/-! Split a time window into its middle and short boundary windows. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngC_cap_split {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (P : Pm)
    (D : Block N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad)
    (H : Entries N) (z U : ℝ) (m : ℕ) {t r b : ℝ}
    (ht : t ∈ Icc 0 D.tf) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hedge : ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ t → β - α ≤ r →
      lngC_cap_Fam P D H z U m b α β)
    (hmain : r ≤ t - r → lngC_cap_Fam P D H z U m b r (t-r)) :
    lngC_cap_Fam P D H z U m (3*b) 0 t := by
  by_cases hmiddle : r ≤ t - r
  · have hrt : r ≤ t := by linarith
    have hct : t - r ≤ t := sub_le_self _ hr
    have hleft := hedge 0 r le_rfl hr hrt (by simp)
    have hright := hedge (t - r) t (hr.trans hmiddle) hct le_rfl (by linarith)
    have h := lngC_cap_append hD hN hpad hleft (hmain hmiddle) le_rfl hr hmiddle (hct.trans ht.2)
    exact lngC_cap_mono (lngC_cap_append hD hN hpad h hright le_rfl (hr.trans hmiddle) hct ht.2)
      (by linarith)
  · let s := min r t
    have hs₀ : 0 ≤ s := le_min hr ht.1
    have hst : s ≤ t := min_le_right _ _
    have hsr : s ≤ r := min_le_left _ _
    have hright : t - s ≤ r := by
      dsimp only [s]
      rcases le_total r t with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h, sub_self]
        exact hr
    exact lngC_cap_mono
      (lngC_cap_append hD hN hpad (hedge 0 s le_rfl hs₀ hst (by simpa using hsr))
        (hedge s t hs₀ hst le_rfl hright) le_rfl hs₀ hst ht.2) (by linarith)

theorem lngC_cap_count {N : ℕ} (hN : 2 ≤ N) {z U a α β : ℝ} (hz : 0 ≤ z)
    (ha : 0 < a) (hspan : β - α ≤ 2 * (sc z N * max 1 U) * a)
    {n : ℕ} (hn : (n : ℝ) ≤ (β-α)/a + 1) :
    (n : ℝ) ≤ 3 * (sc z N * max 1 U) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsc : 1 ≤ sc z N := by
    unfold sc
    rw [← Real.rpow_zero (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ hz
  have hprod : 1 ≤ sc z N * max 1 U := by
    simpa only [one_mul] using mul_le_mul hsc (le_max_left 1 U) zero_le_one (zero_le_one.trans hsc)
  have hdiv := (div_le_iff₀ ha).mpr hspan
  linarith

theorem lngC_cap_span {N : ℕ} (hN : 2 ≤ N) (z U : ℝ) :
    2 * (sc z N * max 1 U) * lngC_slabLen N z U = 2 * sc xT N := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hU : 0 < max 1 U := zero_lt_one.trans_le (le_max_left _ _)
  have hscale : sc z N * sc (xT - z) N = sc xT N := by
    unfold sc
    rw [← Real.rpow_add hN₀, add_sub_cancel]
  rw [lngC_slabLen, ← hscale]
  field_simp

end ChaosF.Proofs

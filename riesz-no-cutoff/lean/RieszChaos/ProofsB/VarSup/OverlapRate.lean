module

public import RieszChaos.ProofsB.VarSup.OverlapData

@[expose] public section

namespace RieszChaos.ProofsB

/-- The endpoint correction and the integrated residual give the two scales in
the overlap estimate. -/
theorem varSup_overlap_rate {N : ℕ} (hN : 0 < N) {ε C K A B R s t V : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) (hst : s ≤ t)
    (hA : A ≤ K * (N : ℝ)^ε * (N : ℝ)^(-coulombOmega))
    (hR : R ≤ K * (N : ℝ)^ε * (N : ℝ)^coulombOmega)
    (hV : V ≤ 2 * Real.exp C * A + (t - s) * (Real.exp C * (R + B))) :
    V ≤ (Real.exp C * (2 * K + B)) * (N : ℝ)^ε * varSupOverlapRate N (t - s) := by
  have hbase : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hε₁ : 1 ≤ (N : ℝ)^ε := Real.one_le_rpow hbase hε.le
  have hω₁ : 1 ≤ (N : ℝ)^coulombOmega := Real.one_le_rpow hbase coulombOmega_pos.le
  have hexp : 0 ≤ Real.exp C := zero_le_one.trans (Real.one_le_exp_iff.mpr hC)
  have hfactor : 1 ≤ (N : ℝ)^ε * (N : ℝ)^coulombOmega :=
    one_le_mul_of_one_le_of_one_le hε₁ hω₁
  have hK1 : 2 * K ≤ 2 * K + B := le_add_of_nonneg_right hB
  have hK2 : K + B ≤ 2 * K + B := by linarith
  have hEnd : 2 * Real.exp C * A ≤ Real.exp C * (2 * K + B) * (N : ℝ)^ε *
      (N : ℝ)^(-coulombOmega) := by
    calc
      2 * Real.exp C * A ≤ 2 * Real.exp C * (K * (N : ℝ)^ε * (N : ℝ)^(-coulombOmega)) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hexp)
      _ = (2 * K) * (Real.exp C * (N : ℝ)^ε * (N : ℝ)^(-coulombOmega)) := by ring
      _ ≤ (2 * K + B) * (Real.exp C * (N : ℝ)^ε * (N : ℝ)^(-coulombOmega)) :=
        mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ = _ := by ring
  have hInt : R + B ≤ (2 * K + B) * (N : ℝ)^ε * (N : ℝ)^coulombOmega := by
    calc
      R + B ≤ K * ((N : ℝ)^ε * (N : ℝ)^coulombOmega) + B := by rw [← mul_assoc]; gcongr
      _ ≤ K * ((N : ℝ)^ε * (N : ℝ)^coulombOmega) +
          B * ((N : ℝ)^ε * (N : ℝ)^coulombOmega) :=
        add_le_add le_rfl (le_mul_of_one_le_right hB hfactor)
      _ = (K + B) * ((N : ℝ)^ε * (N : ℝ)^coulombOmega) := by ring
      _ ≤ (2 * K + B) * ((N : ℝ)^ε * (N : ℝ)^coulombOmega) :=
        mul_le_mul_of_nonneg_right hK2 (by positivity)
      _ = _ := by ring
  calc
    V ≤ 2 * Real.exp C * A + (t - s) * (Real.exp C * (R + B)) := hV
    _ ≤ _ := (add_le_add hEnd (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hInt hexp) (sub_nonneg.mpr hst))).trans_eq (by
        unfold varSupOverlapRate
        ring)

/-- A bound on the weighted sum of two nonnegative quantities bounds each
quantity at its corresponding reciprocal scale. -/
theorem varSup_overlap_split {N : ℕ} (hN : 0 < N) {A R K : ℝ}
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hk : 0 ≤ K)
    (h : ENNReal.ofReal ((N : ℝ)^coulombOmega * A + (N : ℝ)^(-coulombOmega) * R)
      ≤ ENNReal.ofReal K) :
    A ≤ K * (N : ℝ)^(-coulombOmega) ∧ R ≤ K * (N : ℝ)^coulombOmega := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hω : 0 < (N : ℝ)^coulombOmega := Real.rpow_pos_of_pos hn _
  have hω' : 0 < (N : ℝ)^(-coulombOmega) := Real.rpow_pos_of_pos hn _
  have hb := (ENNReal.ofReal_le_ofReal_iff hk).mp h
  have h₁ := (le_add_of_nonneg_right (mul_nonneg hω'.le hr)).trans hb
  have h₂ := (le_add_of_nonneg_left (mul_nonneg hω.le ha)).trans hb
  constructor
  · rw [Real.rpow_neg hn.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ hω).mpr (by simpa only [mul_comm] using h₁)
  · rw [← inv_inv ((N : ℝ)^coulombOmega), ← Real.rpow_neg hn.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ hω').mpr (by simpa only [mul_comm] using h₂)

end RieszChaos.ProofsB

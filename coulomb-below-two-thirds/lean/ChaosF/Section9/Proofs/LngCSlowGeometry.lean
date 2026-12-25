module

public import ChaosF.Section9.Proofs.LngCShellFlight
public import ChaosF.Section3.Proofs.EncCountB

/-! Comparison of slab marks with full-window marks for slow contacts. -/

@[expose] public section

namespace ChaosF.Proofs

lemma lngC_slow_box {a w σ r : ℝ} (ha : 0 < a) (hw : 0 < w)
    {e : cp_Lat} {q : Phase} (hf : lngC_floor a w (r - σ) e q.1 q.2) :
    ‖Sparse.mark a σ r q - w • mx_pt e‖ ≤ w := by
  obtain ⟨hx, hv⟩ := lngC_shell_centre ha hw hf
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  swap
  · change ‖q.2 - w • (mx_pt e).2‖ ≤ w
    rwa [norm_sub_rev]
  change ‖a⁻¹ • (q.1 - (r - σ) • q.2) - w • (mx_pt e).1‖ ≤ w
  have heq : a⁻¹ • (q.1 - (r - σ) • q.2) - w • (mx_pt e).1 =
      a⁻¹ • ((q.1 - (r - σ) • q.2) - (a * w) • (mx_pt e).1) := by
    simp only [smul_sub, smul_smul]
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_le_iff₀ ha, norm_sub_rev]
  exact hx

lemma lngC_slow_rescale {a H σ u r : ℝ} (ha : 0 < a) (haH : a ≤ 2 * H)
    (hσ : σ ∈ Set.Icc 0 (2 * H)) (p q : Phase) :
    ‖Sparse.mark H 0 u p - Sparse.mark H 0 r q‖ ≤
      5 * ‖Sparse.mark a σ u p - Sparse.mark a σ r q‖ := by
  have hH : 0 < H := by linarith
  let m := Sparse.mark a σ u p - Sparse.mark a σ r q
  have heq : Sparse.mark H 0 u p - Sparse.mark H 0 r q =
      (H⁻¹ • (a • m.1 - σ • m.2), m.2) := by
    refine Prod.ext ?_ rfl
    dsimp [m, Sparse.mark]
    rw [smul_sub a, smul_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, one_smul, ← smul_sub]
    simp only [sub_zero]
    congr 1
    module
  rw [heq, Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖H⁻¹ • (a • m.1 - σ • m.2)‖ ≤ 5 * ‖m‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le), inv_mul_le_iff₀ hH]
    calc
      _ ≤ a * ‖m.1‖ + σ * ‖m.2‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hσ.1] using
          norm_sub_le (a • m.1) (σ • m.2)
      _ ≤ a * ‖m‖ + σ * ‖m‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le m) ha.le)
          (mul_le_mul_of_nonneg_left (norm_snd_le m) hσ.1)
      _ ≤ H * (5 * ‖m‖) := by
        calc
          _ = (a + σ) * ‖m‖ := by ring
          _ ≤ (5 * H) * ‖m‖ := mul_le_mul_of_nonneg_right (by linarith [hσ.2]) (norm_nonneg _)
          _ = _ := by ring
  · exact (norm_snd_le m).trans (by linarith [norm_nonneg m])

lemma lngC_slow_geometry {a w H U σ u r : ℝ} (ha : 0 < a) (haH : a ≤ 2 * H)
    (hw : 0 < w) (hwU : w ≤ U / 1000) (hσ : σ ∈ Set.Icc 0 (2 * H))
    (hr : r ∈ Set.Icc 0 (2 * H)) {e : cp_Lat} {p q j z₀ : Phase}
    (hf : lngC_floor a w (r - σ) e q.1 q.2)
    (hp : ‖Sparse.mark a σ u p - w • mx_pt e‖ ≤ 10 * w)
    (hx : ‖q.1 - j.1‖ ≤ a * U) (hv : ‖q.2 - j.2‖ ≤ 3 * U)
    (hj : ‖Sparse.mark H 0 r j - z₀‖ ≤ 10 * U) :
    ‖Sparse.mark H 0 u p - z₀‖ ≤ 100 * U := by
  have hH : 0 < H := by linarith
  have hU : 0 ≤ U := by linarith
  have hslab : ‖Sparse.mark a σ u p - Sparse.mark a σ r q‖ ≤ 11 * w := by
    have hb := lngC_slow_box ha hw hf
    have h := norm_sub_le (Sparse.mark a σ u p - w • mx_pt e)
      (Sparse.mark a σ r q - w • mx_pt e)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  have hfull : ‖Sparse.mark H 0 u p - Sparse.mark H 0 r q‖ ≤ 55 * w := by
    linarith [lngC_slow_rescale (u := u) (r := r) ha haH hσ p q]
  have hqj : ‖Sparse.mark H 0 r q - Sparse.mark H 0 r j‖ ≤ 15 * U := by
    have h := ec_mark_diff_le H r hH hr.1 hr.2 q j
    change _ ≤ 3 * (‖q.2 - j.2‖ + ‖q.1 - j.1‖ / H) at h
    have hdiv : ‖q.1 - j.1‖ / H ≤ 2 * U := (div_le_iff₀ hH).2 <|
      hx.trans (by nlinarith [mul_le_mul_of_nonneg_right haH hU])
    linarith
  linarith [norm_sub_le_norm_sub_add_norm_sub (Sparse.mark H 0 u p) (Sparse.mark H 0 r q) z₀,
    norm_sub_le_norm_sub_add_norm_sub (Sparse.mark H 0 r q) (Sparse.mark H 0 r j) z₀]

end ChaosF.Proofs

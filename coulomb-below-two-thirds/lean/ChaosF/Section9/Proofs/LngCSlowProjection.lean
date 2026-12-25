module

public import ChaosF.Section9.Proofs.LngCShellFlight

/-! Projection estimates for a shell contact and its neighboring trajectories. -/

@[expose] public section

namespace ChaosF.Proofs

lemma lngC_slow_projection {a w σ U r : ℝ} (ha : 0 < a) (hw : 0 < w) (hwU : w ≤ U / 1000)
    {e : cp_Lat} {x v vj : Pos} (hf : lngC_floor a w (r - σ) e x v)
    (hv : U / 2 ≤ ‖v - vj‖) :
    ∃ d : Pos, ‖d‖ = 1 ∧ ∀ (u : ℝ) (z : Phase) (vj' : Pos),
      ‖Sparse.mark a σ u z - w • mx_pt e‖ ≤ 10 * w →
      ‖vj' - vj‖ ≤ U / 8 →
      U / 4 ≤ inner ℝ d (z.2 - vj') := by
  have hpos : 0 < ‖v - vj‖ := by linarith
  let d := ‖v - vj‖⁻¹ • (v - vj)
  have hd : ‖d‖ = 1 := by
    unfold d
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hproj : inner ℝ d (v - vj) = ‖v - vj‖ := by
    unfold d
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']
  refine ⟨d, hd, ?_⟩
  intro u z vj' hz hj
  have hc : ‖z.2 - w • (mx_pt e).2‖ ≤ 10 * w :=
    (norm_snd_le (Sparse.mark a σ u z - w • mx_pt e)).trans hz
  have hcv := (lngC_shell_centre ha hw hf).2
  have hzv : ‖z.2 - v‖ ≤ 11 * w := by
    have h := norm_sub_le (z.2 - w • (mx_pt e).2) (v - w • (mx_pt e).2)
    rw [sub_sub_sub_cancel_right, norm_sub_rev v] at h
    linarith
  have hdiff : ‖(z.2 - vj') - (v - vj)‖ ≤ 11 * w + U / 8 := by
    rw [show (z.2 - vj') - (v - vj) = (z.2 - v) - (vj' - vj) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hzv hj)
  have hb := (abs_real_inner_le_norm d ((z.2 - vj') - (v - vj))).trans
    (by simpa only [hd, one_mul] using hdiff)
  rw [inner_sub_right, hproj] at hb
  linarith [(abs_le.mp hb).1]

lemma lngC_slow_proj_deriv {X Y : ℝ → Pos} {v v' d : Pos} {I : Set ℝ} {u : ℝ}
    (hX : HasDerivWithinAt X v I u) (hY : HasDerivWithinAt Y v' I u) :
    HasDerivWithinAt (fun s => inner ℝ d (X s - Y s)) (inner ℝ d (v - v')) I u := by
  have hc : HasDerivWithinAt (fun _ : ℝ => d) 0 I u := hasDerivWithinAt_const u I d
  simpa only [inner_zero_left, add_zero, Pi.sub_apply] using hc.inner ℝ (hX.sub hY)

lemma lngC_slow_proj_lip {d : Pos} (hd : ‖d‖ = 1) (x x' y : Pos) :
    |inner ℝ d (x - y) - inner ℝ d (x' - y)| ≤ ‖x - x'‖ := by
  rw [← inner_sub_right, sub_sub_sub_cancel_right]
  simpa only [hd, one_mul] using abs_real_inner_le_norm d (x - x')

end ChaosF.Proofs

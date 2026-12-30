module

public import RieszChaos.ProofsB.ShellVisits

/-!
# Grönwall estimates for a pair of characteristics (input to M1 sup, TeX eq:shell)

Forward estimate: if `|Y'| = |W|` and `|W'| ≤ Λ |Y|` on `[0,H]`, `|Y 0| ≤ 2r`, then
`|W t - W 0| ≤ 2Λ H (2r + H |W 0|)` and `|Y t - Y 0 - t W 0| ≤ 2Λ H (2r + H |W 0|) t`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-- Forward Grönwall estimate for `(W - W 0, Y - Y 0 - t W 0)`. -/
theorem shl_pair_forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ H r : ℝ} {Y W G : ℝ → E} (hΛ : 0 ≤ Λ) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hΛH : (Λ + 1) * H ≤ 1)
    (hYc : ContinuousOn Y (Icc 0 H)) (hWc : ContinuousOn W (Icc 0 H))
    (hY : ∀ t ∈ Ico 0 H, HasDerivWithinAt Y (W t) (Ici t) t)
    (hW : ∀ t ∈ Ico 0 H, HasDerivWithinAt W (G t) (Ici t) t)
    (hG : ∀ t ∈ Icc 0 H, ‖G t‖ ≤ Λ * ‖Y t‖)
    (hY0 : ‖Y 0‖ ≤ 2 * r) :
    ∀ t ∈ Icc 0 H,
      ‖W t - W 0‖ ≤ 2 * Λ * (2 * r + H * ‖W 0‖) * H ∧
      ‖Y t - Y 0 - t • W 0‖ ≤ 2 * Λ * (2 * r + H * ‖W 0‖) * t := by
  set b : ℝ := ‖W 0‖ with hb
  set ε : ℝ := Λ * (2 * r + H * b) with hε
  set K : ℝ := Λ + 1 with hK
  set f : ℝ → E × E := fun t => (W t - W 0, Y t - Y 0 - t • W 0) with hf
  set f' : ℝ → E × E := fun t => (G t, W t - W 0) with hf'
  have hKpos : 0 < K := by positivity
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ 2 * r + H * b := by positivity
    positivity
  have hfc : ContinuousOn f (Icc 0 H) := by
    refine ContinuousOn.prodMk (hWc.sub continuousOn_const) ?_
    refine (hYc.sub continuousOn_const).sub ?_
    exact continuousOn_id.smul continuousOn_const
  have hfd : ∀ t ∈ Ico 0 H, HasDerivWithinAt f (f' t) (Ici t) t := by
    intro t ht
    refine (hW t ht).sub_const (W 0) |>.prodMk ?_
    have hlin : HasDerivWithinAt (fun r : ℝ => r • W 0) (W 0) (Ici t) t := by
      simpa using ((hasDerivAt_id t).smul_const (W 0)).hasDerivWithinAt
    exact ((hY t ht).sub_const (Y 0)).sub hlin
  have hfb : ∀ t ∈ Ico 0 H, ‖f' t‖ ≤ K * ‖f t‖ + ε := by
    intro t ht
    have htI : t ∈ Icc 0 H := ⟨ht.1, ht.2.le⟩
    have hA : ‖W t - W 0‖ ≤ ‖f t‖ := by
      simp only [hf, Prod.norm_def]; exact le_max_left _ _
    have hB : ‖Y t - Y 0 - t • W 0‖ ≤ ‖f t‖ := by
      simp only [hf, Prod.norm_def]; exact le_max_right _ _
    have hGb : ‖G t‖ ≤ Λ * (2 * r + ‖f t‖ + H * b) := by
      have h1 : ‖Y t‖ ≤ ‖Y 0‖ + ‖Y t - Y 0 - t • W 0‖ + t * b := by
        have : Y t = Y 0 + (Y t - Y 0 - t • W 0) + t • W 0 := by abel
        calc ‖Y t‖ = ‖Y 0 + (Y t - Y 0 - t • W 0) + t • W 0‖ := by rw [← this]
          _ ≤ ‖Y 0‖ + ‖Y t - Y 0 - t • W 0‖ + ‖t • W 0‖ := norm_add₃_le
          _ = ‖Y 0‖ + ‖Y t - Y 0 - t • W 0‖ + t * b := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htI.1]
      have h2 : t * b ≤ H * b := mul_le_mul_of_nonneg_right htI.2 (norm_nonneg _)
      calc ‖G t‖ ≤ Λ * ‖Y t‖ := hG t htI
        _ ≤ Λ * (2 * r + ‖f t‖ + H * b) := by
          apply mul_le_mul_of_nonneg_left _ hΛ
          linarith [hY0, h1, h2, hB]
    have hf'n : ‖f' t‖ ≤ max ‖G t‖ ‖W t - W 0‖ := by
      simp only [hf', Prod.norm_def]; exact le_rfl
    have hmax : max ‖G t‖ ‖W t - W 0‖ ≤ K * ‖f t‖ + ε := by
      refine max_le ?_ ?_
      · calc ‖G t‖ ≤ Λ * (2 * r + ‖f t‖ + H * b) := hGb
          _ = Λ * ‖f t‖ + ε := by rw [hε]; ring
          _ ≤ K * ‖f t‖ + ε := by
            have := norm_nonneg (f t); nlinarith
      · nlinarith [norm_nonneg (f t)]
    exact hf'n.trans hmax
  have ha : ‖f 0‖ ≤ 0 := by simp [hf]
  have hG' := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f')
    hfc hfd ha hfb
  intro t ht
  have h := hG' t ht
  have ht' : 0 ≤ t := ht.1
  have htH : t ≤ H := ht.2
  have hKt : K * t ≤ 1 := by nlinarith
  have hgb : gronwallBound 0 K ε (t - 0) = ε / K * (Real.exp (K * t) - 1) := by
    simp only [gronwallBound, hKpos.ne', if_false, sub_zero]
    ring
  have hexp : Real.exp (K * t) - 1 ≤ 2 * (K * t) := by
    have := Real.exp_bound' (x := K * t) (by positivity) hKt (n := 1) (by norm_num)
    simp at this
    nlinarith [Real.add_one_le_exp (K * t)]
  have hbound : ‖f t‖ ≤ 2 * ε * t := by
    rw [hgb] at h
    calc ‖f t‖ ≤ ε / K * (Real.exp (K * t) - 1) := h
      _ ≤ ε / K * (2 * (K * t)) := mul_le_mul_of_nonneg_left hexp (div_nonneg hε0 hKpos.le)
      _ = 2 * ε * t := by field_simp
  have hA : ‖W t - W 0‖ ≤ ‖f t‖ := by
    simp only [hf, Prod.norm_def]; exact le_max_left _ _
  have hB : ‖Y t - Y 0 - t • W 0‖ ≤ ‖f t‖ := by
    simp only [hf, Prod.norm_def]; exact le_max_right _ _
  constructor
  · calc ‖W t - W 0‖ ≤ 2 * ε * t := hA.trans hbound
      _ ≤ 2 * ε * H := by
        apply mul_le_mul_of_nonneg_left htH; positivity
      _ = 2 * Λ * (2 * r + H * b) * H := by rw [hε]; ring
  · calc ‖Y t - Y 0 - t • W 0‖ ≤ 2 * ε * t := hB.trans hbound
      _ = 2 * Λ * (2 * r + H * b) * t := by rw [hε]; ring

end RieszChaos.ProofsB

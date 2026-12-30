module

public import RieszChaos.ProofsB.VarSup.LossDilation

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-- A strictly positive rescaled model integral yields arbitrarily large encounter integrals. -/
theorem varSup_loss_diverges {α t σ C : ℝ} (ha : 1 < α) (hσ : σ ∈ Ioo 0 t)
    (F : ℝ → ℝ → ℝ) (e W A : Pos)
    (he : ‖e‖ = 1) (heW : ⟪e, W⟫_ℝ = 0) (hA : 0 < ⟪A, e⟫_ℝ)
    (hm : ∀ r : ℝ, 0 < r → Measurable (F r))
    (hb : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ s ∈ Icc 0 t, |F r s| ≤ C * ((r + |s - σ|) / 2) ^ (-α))
    (hl : ∀ u : ℝ, Tendsto (fun r : ℝ => r ^ α * F r (σ + r * u))
      (𝓝[>] 0) (𝓝 (⟪A, rieszKernel α (e + u • W)⟫_ℝ))) (M : ℝ) :
    ∃ r ∈ Ioc (0 : ℝ) 1, M < ∫ s in Icc 0 t, F r s := by
  obtain ⟨hi, hlim⟩ := varSup_loss_dilation ha hσ F _ hm hb hl
  have hmodel := varSup_loss_model_pos α e W A he heW hA hi
  have hp : 0 < α - 1 := sub_pos.mpr ha
  have hM : Tendsto (fun r : ℝ => r ^ (α - 1) * M) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => r ^ (α - 1) * M) :=
      (Real.continuous_rpow_const hp.le).mul continuous_const
    have ht := hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    simpa [ContinuousWithinAt, Real.zero_rpow hp.ne'] using ht
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hone : ∀ᶠ r : ℝ in 𝓝 0, r ≤ 1 := Iic_mem_nhds zero_lt_one
  have hex : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 ∧ M < ∫ s in Icc 0 t, F r s := by
    filter_upwards [hpos, hone.filter_mono nhdsWithin_le_nhds, hM.eventually_lt hlim hmodel]
      with r hr hr₁ hlt
    exact ⟨⟨hr, hr₁⟩, lt_of_mul_lt_mul_left hlt (Real.rpow_nonneg hr.le _)⟩
  obtain ⟨r, hr, hr'⟩ := hex.exists
  exact ⟨r, hr, hr'⟩

end RieszChaos.ProofsB

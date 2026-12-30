module

public import RieszChaos.ProofsB.SoftReverse.Sde3Gen

/-! # Chain rule for a Volterra-type function along a curve (prefix `sde3_`, step T4)

`sde3_chain_gen`: if `Ψ r' a - Ψ r a = -∫_r^{r'} h u a du` (Volterra representation on `J`), `h` is
continuous at `(r0,a0)` jointly, `Ψ r0` is differentiable at `a0`, and `x` is differentiable at
`r0` with `x r0 = a0`, then `r ↦ Ψ r (x r)` has derivative `-h r0 a0 + D v` at `r0`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-- Chain rule for a function with an integral (Volterra) representation in its first variable. -/
theorem sde3_chain_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : ℝ → E → ℝ) (h : ℝ → E → ℝ) {r0 : ℝ} {a0 : E} {D : E →L[ℝ] ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 r0)
    (hvol : ∀ r ∈ J, ∀ r' ∈ J, ∀ a : E, Ψ r' a - Ψ r a = -∫ u in r..r', h u a)
    (hint : ∀ r ∈ J, ∀ r' ∈ J, ∀ a : E, IntervalIntegrable (fun u => h u a) volume r r')
    (hh : ContinuousAt (fun p : ℝ × E => h p.1 p.2) (r0, a0))
    (hΨ : HasFDerivAt (fun a => Ψ r0 a) D a0)
    {x : ℝ → E} {v : E} (hx : HasDerivAt x v r0) (hx0 : x r0 = a0) :
    HasDerivAt (fun r => Ψ r (x r)) (-h r0 a0 + D v) r0 := by
  have hr0J : r0 ∈ J := mem_of_mem_nhds hJ
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [hx0]
  have hK : 0 < 1 + ‖v‖ + ‖D‖ := by positivity
  obtain ⟨η, hηpos, hη1, hηK⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * (1 + ‖v‖ + ‖D‖) ≤ c / 2 := by
    refine ⟨min 1 (c / (2 * (1 + ‖v‖ + ‖D‖))), lt_min one_pos (div_pos hc (by positivity)),
      min_le_left _ _, ?_⟩
    calc min 1 (c / (2 * (1 + ‖v‖ + ‖D‖))) * (1 + ‖v‖ + ‖D‖)
        ≤ c / (2 * (1 + ‖v‖ + ‖D‖)) * (1 + ‖v‖ + ‖D‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = c / 2 := by field_simp
  -- (1) the derivative of `x` at `r0`
  have hxlin : ∀ᶠ r in 𝓝 r0, ‖x r - a0 - (r - r0) • v‖ ≤ η * ‖r - r0‖ := by
    have h1 := hasDerivAt_iff_isLittleO.1 hx
    rw [hx0] at h1
    exact Asymptotics.isLittleO_iff.1 h1 hηpos
  -- (2) differentiability of `Ψ r0` at `a0`
  have hΨo : ∀ᶠ a in 𝓝 a0, ‖Ψ r0 a - Ψ r0 a0 - D (a - a0)‖ ≤ η * ‖a - a0‖ :=
    Asymptotics.isLittleO_iff.1 hΨ.isLittleO hηpos
  have hxT : Tendsto x (𝓝 r0) (𝓝 a0) := by
    have := hx.continuousAt.tendsto
    rwa [hx0] at this
  have hΨx : ∀ᶠ r in 𝓝 r0, ‖Ψ r0 (x r) - Ψ r0 a0 - D (x r - a0)‖ ≤ η * ‖x r - a0‖ :=
    hxT.eventually hΨo
  -- (3) the integral term
  have hev : ∀ᶠ p in 𝓝 (r0, a0), ‖h p.1 p.2 - h r0 a0‖ < c / 2 := by
    have hc' : Tendsto (fun p : ℝ × E => h p.1 p.2) (𝓝 (r0, a0)) (𝓝 (h r0 a0)) := hh
    filter_upwards [Metric.tendsto_nhds.1 hc' (c / 2) (by linarith)] with p hp
    rwa [dist_eq_norm] at hp
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1 hev
  have hxc : ∀ᶠ r in 𝓝 r0, dist (x r) a0 < δ := Metric.tendsto_nhds.1 hxT δ hδ
  have hball : ∀ᶠ r in 𝓝 r0, dist r r0 < δ :=
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy => hy⟩
  have hbound : ∀ᶠ r in 𝓝 r0, ∀ u ∈ uIcc r0 r, ‖h u (x r) - h r0 a0‖ ≤ c / 2 := by
    filter_upwards [hxc, hball] with r hr1 hr2 u hu
    have hr2' : |r - r0| < δ := by simpa [Real.dist_eq] using hr2
    have hr2'' := abs_lt.1 hr2'
    have hu' : dist u r0 < δ := by
      rw [Real.dist_eq, abs_lt]
      rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
        linarith [hr2''.1, hr2''.2]
    have hpair : dist (u, x r) (r0, a0) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hu' hr1
    exact (hδh hpair).le
  have hI : ∀ᶠ r in 𝓝 r0, ‖Ψ r (x r) - Ψ r0 (x r) + (r - r0) * h r0 a0‖ ≤ c / 2 * ‖r - r0‖ := by
    filter_upwards [hJ, hbound] with r hrJ hb
    have hv := hvol r0 hr0J r hrJ (x r)
    have hiv : ∫ u in r0..r, (h u (x r) - h r0 a0)
        = (∫ u in r0..r, h u (x r)) - (r - r0) * h r0 a0 := by
      rw [intervalIntegral.integral_sub (hint r0 hr0J r hrJ (x r)) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have hnorm : ‖∫ u in r0..r, (h u (x r) - h r0 a0)‖ ≤ c / 2 * |r - r0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => hb u ?_)
      exact Set.uIoc_subset_uIcc hu
    have heq : Ψ r (x r) - Ψ r0 (x r) + (r - r0) * h r0 a0
        = -∫ u in r0..r, (h u (x r) - h r0 a0) := by
      rw [hiv]
      linarith [hv]
    rw [heq, norm_neg]
    simpa [Real.norm_eq_abs] using hnorm
  -- (4) assembly
  filter_upwards [hI, hΨx, hxlin] with r hr1 hr2 hr3
  have hDe : D (x r - a0 - (r - r0) • v) = D (x r - a0) - (r - r0) * D v := by
    rw [map_sub, map_smul, smul_eq_mul]
  have hsplit : Ψ r (x r) - Ψ r0 a0 - (r - r0) * (-h r0 a0 + D v)
      = (Ψ r (x r) - Ψ r0 (x r) + (r - r0) * h r0 a0)
        + (Ψ r0 (x r) - Ψ r0 a0 - D (x r - a0))
        + D (x r - a0 - (r - r0) • v) := by
    rw [hDe]
    ring
  have hxa : ‖x r - a0‖ ≤ (1 + ‖v‖) * ‖r - r0‖ := by
    have h1 := norm_add_le (x r - a0 - (r - r0) • v) ((r - r0) • v)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h1
    have h3 : ‖x r - a0 - (r - r0) • v‖ ≤ ‖r - r0‖ :=
      hr3.trans (mul_le_of_le_one_left (norm_nonneg _) hη1)
    have h4 : |r - r0| = ‖r - r0‖ := (Real.norm_eq_abs _).symm
    rw [h4] at h1
    nlinarith [h1, h3]
  have hT2 : ‖Ψ r0 (x r) - Ψ r0 a0 - D (x r - a0)‖ ≤ η * ((1 + ‖v‖) * ‖r - r0‖) :=
    hr2.trans (mul_le_mul_of_nonneg_left hxa hηpos.le)
  have hDe' : ‖D (x r - a0 - (r - r0) • v)‖ ≤ ‖D‖ * (η * ‖r - r0‖) :=
    (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr3 (norm_nonneg _))
  have ht0 := norm_nonneg (r - r0)
  have hkey : η * ((1 + ‖v‖) * ‖r - r0‖) + ‖D‖ * (η * ‖r - r0‖) ≤ c / 2 * ‖r - r0‖ := by
    calc η * ((1 + ‖v‖) * ‖r - r0‖) + ‖D‖ * (η * ‖r - r0‖)
        = (η * (1 + ‖v‖ + ‖D‖)) * ‖r - r0‖ := by ring
      _ ≤ c / 2 * ‖r - r0‖ := mul_le_mul_of_nonneg_right hηK ht0
  show ‖Ψ r (x r) - Ψ r0 a0 - (r - r0) • (-h r0 a0 + D v)‖ ≤ c * ‖r - r0‖
  rw [smul_eq_mul, hsplit]
  have htri : ‖(Ψ r (x r) - Ψ r0 (x r) + (r - r0) * h r0 a0)
        + (Ψ r0 (x r) - Ψ r0 a0 - D (x r - a0))
        + D (x r - a0 - (r - r0) • v)‖
      ≤ ‖Ψ r (x r) - Ψ r0 (x r) + (r - r0) * h r0 a0‖
        + ‖Ψ r0 (x r) - Ψ r0 a0 - D (x r - a0)‖ + ‖D (x r - a0 - (r - r0) • v)‖ := by
    linarith [norm_add_le ((Ψ r (x r) - Ψ r0 (x r) + (r - r0) * h r0 a0)
        + (Ψ r0 (x r) - Ψ r0 a0 - D (x r - a0))) (D (x r - a0 - (r - r0) • v)),
      norm_add_le (Ψ r (x r) - Ψ r0 (x r) + (r - r0) * h r0 a0)
        (Ψ r0 (x r) - Ψ r0 a0 - D (x r - a0))]
  nlinarith [htri, hr1, hT2, hDe', hkey]

end RieszChaos.ProofsB

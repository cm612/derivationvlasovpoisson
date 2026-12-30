module

public import RieszChaos.ProofsB.ZeroSub.ZskWeight

/-! # Uniform common-space convergence under endpoint bounds -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- Weighted bounds and convergence on the positive support suffice for
uniform second-norm convergence of density-weighted kernels. -/
theorem zsk_lift_converges {I : Set ℝ} {u : ℕ → Phase → ℝ} {u₀ : Phase → ℝ}
    {K : ℕ → ℝ → Phase → Phase → ℝ} {K₀ : ℝ → Phase → Phase → ℝ}
    {B : Phase × Phase → ℝ} {C lam : ℝ}
    (hu : ∀ n z, 0 < u n z) (hu₀ : ∀ z, 0 ≤ u₀ z)
    (hm : ∀ n, Measurable (u n)) (hm₀ : Measurable u₀)
    (hlim : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (u₀ z)))
    (hKm : ∀ n t, t ∈ I → Measurable (Function.uncurry (K n t)))
    (hK₀m : ∀ t, t ∈ I → Measurable (Function.uncurry (K₀ t)))
    (hlam : lam < 1 / 4) (hC : 0 ≤ C)
    (hK : ∀ n t, t ∈ I → ∀ z w,
      ‖K n t z w‖ ≤ C * (u n z) ^ (-(2 * lam)) * (u n w) ^ (-(2 * lam)))
    (hB : ∀ n (p : Phase × Phase), u n p.1 * u n p.2 ≤ B p)
    (hBi : ∫⁻ p, (ENNReal.ofReal (B p ^ (1 / 2 - 2 * lam))) ^ 2 ∂volume ≠ ⊤)
    (hconv : ∀ z w, 0 < u₀ z * u₀ w →
      TendstoUniformlyOn (fun n t => K n t z w) (fun t => K₀ t z w) atTop I) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ I,
      eLpNorm (zsbLift (u n) (K n t) - zsbLift u₀ (K₀ t)) 2 volume ≤ ENNReal.ofReal ε := by
  let β : ℝ := 1 / 2 - 2 * lam
  have hβ : 0 < β := by dsimp [β]; linarith
  have hLift (n t) (ht : t ∈ I) (p : Phase × Phase) :
      ‖zsbLift (u n) (K n t) p‖ ≤ C * (u n p.1 * u n p.2) ^ β :=
    zsk_absorb_endpoint_weights (hu n p.1) (hu n p.2) (hK n t ht p.1 p.2)
  have hpt (p : Phase × Phase) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ I, ‖zsbLift (u n) (K n t) p - zsbLift u₀ (K₀ t) p‖ < ε :=
    zsk_weighted_scalar_limit ((hlim p.1).mul (hlim p.2))
      (mul_nonneg (hu₀ p.1) (hu₀ p.2)) hβ (fun n t ht => hLift n t ht p)
      (hconv p.1 p.2) ε hε
  have hb (n t) (ht : t ∈ I) (p : Phase × Phase) :
      ‖zsbLift (u n) (K n t) p‖ ≤ C * B p ^ β :=
    (hLift n t ht p).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (hu n p.1).le (hu n p.2).le) (hB n p) hβ.le) hC)
  have hb₀ (t) (ht : t ∈ I) (p : Phase × Phase) :
      ‖zsbLift u₀ (K₀ t) p‖ ≤ C * B p ^ β := by
    have hT : Tendsto (fun n => zsbLift (u n) (K n t) p) atTop
        (𝓝 (zsbLift u₀ (K₀ t) p)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hpt p ε hε] with n hn
      exact hn t ht
    exact le_of_tendsto_of_tendsto' hT.norm tendsto_const_nhds (fun n => hb n t ht p)
  apply zsk_uniform_eLpNorm
    (b := fun p => (ENNReal.ofReal (2 * C)) ^ 2 * (ENNReal.ofReal (B p ^ β)) ^ 2)
  · intro n t ht
    unfold zsbLift
    exact ((Real.continuous_sqrt.measurable.comp
      (((hm n).comp measurable_fst).mul ((hm n).comp measurable_snd))).mul (hKm n t ht)).sub
      ((Real.continuous_sqrt.measurable.comp
      ((hm₀.comp measurable_fst).mul (hm₀.comp measurable_snd))).mul (hK₀m t ht))
  · intro n t ht p
    have hh := (norm_sub_le (zsbLift (u n) (K n t) p) (zsbLift u₀ (K₀ t) p)).trans
      (add_le_add (hb n t ht p) (hb₀ t ht p))
    have hh' : ‖zsbLift (u n) (K n t) p - zsbLift u₀ (K₀ t) p‖ ≤ (2 * C) * B p ^ β := by
      simpa only [two_mul, add_mul] using hh
    rw [← ofReal_norm, ← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal hh') 2
  · rw [lintegral_const_mul']
    · exact ENNReal.mul_ne_top (by finiteness) hBi
    · exact by finiteness
  · exact hpt

#print axioms zsk_lift_converges

end RieszChaos.ProofsB

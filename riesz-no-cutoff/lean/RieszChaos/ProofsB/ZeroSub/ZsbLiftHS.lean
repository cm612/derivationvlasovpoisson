module

public import RieszChaos.ProofsB.ZeroSub.ZskHS

/-! # Hilbert–Schmidt membership via the common endpoint envelope -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- The same domination used in ZskConvergence gives HS membership
for the row operators and for the limiting kernel. -/
theorem zsb_lift_hs {I : Set ℝ} {F : ℕ → ℝ → Phase → ℝ} {f : ℝ → Phase → ℝ}
    {K : ℕ → ℝ → Phase → Phase → ℝ} {K₀ : ℝ → Phase → Phase → ℝ}
    {B : Phase × Phase → ℝ} {C lam : ℝ}
    (hu : ∀ n z, 0 < F n 0 z) (hu₀ : ∀ z, 0 ≤ (f 0) z)
    (hm : ∀ n, Measurable (F n 0)) (hm₀ : Measurable (f 0))
    (hlim : ∀ z, Tendsto (fun n => F n 0 z) atTop (𝓝 ((f 0) z)))
    (hKm : ∀ n t, t ∈ I → Measurable (Function.uncurry (K n t)))
    (hK₀m : ∀ t, t ∈ I → Measurable (Function.uncurry (K₀ t)))
    (hlam : lam < 1 / 4) (hC : 0 ≤ C)
    (hK : ∀ n t, t ∈ I → ∀ z w,
      ‖K n t z w‖ ≤ C * (F n 0 z) ^ (-(2 * lam)) * (F n 0 w) ^ (-(2 * lam)))
    (hB : ∀ n (p : Phase × Phase), F n 0 p.1 * F n 0 p.2 ≤ B p)
    (hBi : ∫⁻ p, (ENNReal.ofReal (B p ^ (1 / 2 - 2 * lam))) ^ 2 ∂volume ≠ ⊤)
    (hconv : ∀ z w, 0 < (f 0) z * (f 0) w →
      TendstoUniformlyOn (fun n t => K n t z w) (fun t => K₀ t z w) atTop I) :
    (∀ n t, t ∈ I → IsHilbertSchmidtKernel (vlasovMeasure (F n) 0) (K n t)) ∧
    (∀ t, t ∈ I → IsHilbertSchmidtKernel (vlasovMeasure f 0) (K₀ t)) := by
  let β : ℝ := 1 / 2 - 2 * lam
  have hβ : 0 < β := by dsimp [β]; linarith
  have hLift (n t) (ht : t ∈ I) (p : Phase × Phase) :
      ‖zsbLift (F n 0) (K n t) p‖ ≤ C * (F n 0 p.1 * F n 0 p.2) ^ β :=
    zsk_absorb_endpoint_weights (hu n p.1) (hu n p.2) (hK n t ht p.1 p.2)
  have hpt (p : Phase × Phase) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ I, ‖zsbLift (F n 0) (K n t) p - zsbLift (f 0) (K₀ t) p‖ < ε :=
    zsk_weighted_scalar_limit ((hlim p.1).mul (hlim p.2))
      (mul_nonneg (hu₀ p.1) (hu₀ p.2)) hβ (fun n t ht => hLift n t ht p)
      (hconv p.1 p.2) ε hε
  have hb (n t) (ht : t ∈ I) (p : Phase × Phase) :
      ‖zsbLift (F n 0) (K n t) p‖ ≤ C * B p ^ β :=
    (hLift n t ht p).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (hu n p.1).le (hu n p.2).le) (hB n p) hβ.le) hC)
  have hb₀ (t) (ht : t ∈ I) (p : Phase × Phase) :
      ‖zsbLift (f 0) (K₀ t) p‖ ≤ C * B p ^ β := by
    have hT : Tendsto (fun n => zsbLift (F n 0) (K n t) p) atTop
        (𝓝 (zsbLift (f 0) (K₀ t) p)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hpt p ε hε] with n hn
      exact hn t ht
    exact le_of_tendsto_of_tendsto' hT.norm tendsto_const_nhds (fun n => hb n t ht p)
  have hi (L : Phase × Phase → ℝ) (hl : ∀ p, ‖L p‖ ≤ C * B p ^ β) :
      (∫⁻ p, ‖L p‖ₑ ^ 2 ∂volume) < ⊤ := by
    apply lt_of_le_of_lt (b := ∫⁻ p, (ENNReal.ofReal C)^2 *
      (ENNReal.ofReal (B p ^ β))^2 ∂volume)
    · apply lintegral_mono
      intro p
      dsimp only
      rw [← ofReal_norm, ← mul_pow, ← ENNReal.ofReal_mul hC]
      exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal (hl p)) 2
    · rw [lintegral_const_mul' _ _ (by finiteness)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by finiteness) hBi)
  exact ⟨fun n t ht => (zsk_hilbertSchmidtKernel_iff (hm n) (fun z => (hu n z).le)
    (hKm n t ht)).mpr (hi _ (hb n t ht)),
    fun t ht => (zsk_hilbertSchmidtKernel_iff hm₀ hu₀ (hK₀m t ht)).mpr (hi _ (hb₀ t ht))⟩

#print axioms zsb_lift_hs

end RieszChaos.ProofsB

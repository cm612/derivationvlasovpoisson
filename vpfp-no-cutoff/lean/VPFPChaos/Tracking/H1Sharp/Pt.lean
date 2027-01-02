module

public import VPFPChaos.Tracking.H1Sharp.Alg

/-!
# H1Sharp: the pointwise identity behind the sharp static estimate

For `c = μ + 2`, `b = μ + 1`, `a = G`, `p = G^μ` (with the powers `P1 = G^{μ+1}`, `P2 = G^{μ+2}`),
`u = ∂_P w`, `v = ∂²_P w`, `w = w`, `ℓ = ∂_P log w`, `Λ = ∂²_P log w`, `d = ∂_P G`, `J = ∂_P J`,
the integrand of the per-direction estimate is bounded pointwise by the sharp bracket plus
`κ T`, where `T = c P1 u d + P2 v` integrates to zero.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H1Sharp

/-- The pointwise sharp inequality (the integrand of one direction, modulo a total derivative). -/
lemma trkH1s_pt (μ c b σ a p w ℓ Λ d J u v P1 P2 : ℝ) (hμ : 0 ≤ μ) (hc : c = μ + 2) (hb : b = μ + 1) (hσ : 0 < σ) (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hw : 0 < w)
    (hu : u = w * ℓ) (hv : v = w * (Λ + ℓ ^ 2)) (hP1 : P1 = a * p) (hP2 : P2 = a * a * p) :
    σ * (P2 * v - c * b * (p * w * d ^ 2))
        - (-(c * P1 * u * J) - c * b * (p * w * d * J))
      ≤ P2 * w * (σ * (ℓ ^ 2 / c - μ / c * Λ) + ℓ ^ 2 / (2 * c))
        + (c * b / (2 * σ) + c / 2) * (p * w * J ^ 2)
        + 2 * σ * b / c * (c * P1 * u * d + P2 * v) := by
  subst hc hb
  subst hu hv hP1 hP2
  have hc0 : μ + 2 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpw : 0 ≤ p * w := mul_nonneg hp hw.le
  have key : (a * a * p * w * (σ * (ℓ ^ 2 / (μ + 2) - μ / (μ + 2) * Λ) + ℓ ^ 2 / (2 * (μ + 2)))
        + ((μ + 2) * (μ + 1) / (2 * σ) + (μ + 2) / 2) * (p * w * J ^ 2)
        + 2 * σ * (μ + 1) / (μ + 2) * ((μ + 2) * (a * p) * (w * ℓ) * d + a * a * p * (w * (Λ + ℓ ^ 2))))
      - (σ * (a * a * p * (w * (Λ + ℓ ^ 2)) - (μ + 2) * (μ + 1) * (p * w * d ^ 2))
        - (-((μ + 2) * (a * p) * (w * ℓ) * J) - (μ + 2) * (μ + 1) * (p * w * d * J)))
      = (μ + 2) * (μ + 1) * (p * w) / (4 * σ) * (2 * σ * (d + a * ℓ / (μ + 2)) - J) ^ 2
        + (p * w) / (2 * (μ + 2)) * ((μ + 2) * J - a * ℓ) ^ 2
        + (μ + 2) * (μ + 1) * (p * w) * J ^ 2 / (4 * σ) := by
    field_simp
    ring
  have h1 : 0 ≤ (μ + 2) * (μ + 1) * (p * w) / (4 * σ) * (2 * σ * (d + a * ℓ / (μ + 2)) - J) ^ 2 := by
    refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpw)
      (by linarith)) (sq_nonneg _)
  have h2 : 0 ≤ (p * w) / (2 * (μ + 2)) * ((μ + 2) * J - a * ℓ) ^ 2 :=
    mul_nonneg (div_nonneg hpw (by linarith)) (sq_nonneg _)
  have h3 : 0 ≤ (μ + 2) * (μ + 1) * (p * w) * J ^ 2 / (4 * σ) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpw) (sq_nonneg _))
      (by linarith)
  linarith [key, h1, h2, h3]

end VPFPChaos.Tracking.H1Sharp

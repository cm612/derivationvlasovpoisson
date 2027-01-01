module

public import VPFPChaos.Tracking.H4.H4FluxAbsorb

/-!
# H4 support: summed projected flux absorption

Sum over the retained labels of the componentwise coefficient form
`trkH4_weighted_flux_absorption_coeff`, yielding the exact `k`-fold
quadratic flux bound consumed by `trkH4_Yineq`.

Main declaration: `trkH4_weighted_flux_sum_absorption`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Summed coefficient form of weighted flux absorption. -/
theorem trkH4_weighted_flux_sum_absorption
    {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk : k ≤ n)
    {q : ℕ} (hq : 2 ≤ q) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ} {t s : ℝ}
    (J : Fin k → (Fin k → Phase) → Pos) (hJm : ∀ i, Measurable (J i))
    (hufin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH4_Hk φ N k z) *
        trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
          trkH4_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    (hFfin : ∀ i : Fin k, (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH4_Hk φ N k z) * ‖J i z‖) ^ q *
          trkH4_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    {ν B C₀ a Y₁ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hY₁ : 0 ≤ Y₁)
    (hflux : ∀ i : Fin k, trkH3_fluxNorm φ m N q lam s k (J i) ≤
      B * trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s +
        C₀ * a * Y₁) :
    ((q : ℝ) * ((q : ℝ) - 1) / (2 * ν) + (q : ℝ) / 2) *
        (∑ i : Fin k, ∫ z : Fin k → Phase,
          (Real.exp (lam s * trkH4_Hk φ N k z) *
            trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
            (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J i z‖) ^ 2 *
            trkH4_Wcal m q k z)
      ≤ (k : ℝ) * ((q : ℝ) ^ 2 / ν) *
          (B ^ 2 * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
            + C₀ ^ 2 * a ^ 2 *
                (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
                Y₁ ^ 2) := by
  have hcomp : ∀ i : Fin k,
      ((q : ℝ) * ((q : ℝ) - 1) / (2 * ν) + (q : ℝ) / 2) *
        (∫ z : Fin k → Phase,
          (Real.exp (lam s * trkH4_Hk φ N k z) *
            trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
            (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J i z‖) ^ 2 *
            trkH4_Wcal m q k z)
      ≤ ((q : ℝ) ^ 2 / ν) *
          (B ^ 2 * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
            + C₀ ^ 2 * a ^ 2 *
                (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
                Y₁ ^ 2) :=
    fun i => trkH4_weighted_flux_absorption_coeff (φ := φ) hφ hN hk hq
      (J := J i) (hJm i) hufin (hFfin i) hν hν1 hB hC₀ ha hY₁ (hflux i)
  calc
    ((q : ℝ) * ((q : ℝ) - 1) / (2 * ν) + (q : ℝ) / 2) *
        (∑ i : Fin k, ∫ z : Fin k → Phase,
          (Real.exp (lam s * trkH4_Hk φ N k z) *
            trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
            (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J i z‖) ^ 2 *
            trkH4_Wcal m q k z)
      = ∑ i : Fin k,
          ((q : ℝ) * ((q : ℝ) - 1) / (2 * ν) + (q : ℝ) / 2) *
            (∫ z : Fin k → Phase,
              (Real.exp (lam s * trkH4_Hk φ N k z) *
                trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
                (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J i z‖) ^ 2 *
                trkH4_Wcal m q k z) := by
            rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin k,
          ((q : ℝ) ^ 2 / ν) *
            (B ^ 2 * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
              + C₀ ^ 2 * a ^ 2 *
                  (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
                  Y₁ ^ 2) :=
            Finset.sum_le_sum fun i _ => hcomp i
    _ = (k : ℝ) * ((q : ℝ) ^ 2 / ν) *
          (B ^ 2 * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
            + C₀ ^ 2 * a ^ 2 *
                (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
                Y₁ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end VPFPChaos.Tracking.H4

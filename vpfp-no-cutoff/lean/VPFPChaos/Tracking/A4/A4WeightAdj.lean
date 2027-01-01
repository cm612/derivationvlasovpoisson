module

public import VPFPChaos.Tracking.A4.A4EnergyBridge
public import VPFPChaos.Tracking.A4.A4Arithmetic

/-!
# A4 support: the adjoint weight coefficient `L^* w`

For the backward generator `D = ∂_s + v·∂_x + E_s(x)·∂_v + ν Δ_v`, integration by
parts against the Gaussian-polynomial weight `w(z) = ⟨x⟩^{-m} e^{-λ|v|²}` produces
the scalar coefficient
`LstarW = [m (v·x)/(1+|x|²) + 2λ (E_s(x)·v) + ν (4λ²|v|² - 6λ)] w`.
This file records that coefficient and proves the pointwise domination
`|LstarW| ≤ C (1+|v|²) w`, with `C` independent of `s, x, v, z, E, ν` (for `ν ∈ [0,1]`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The scalar coefficient `L^* w` for the backward generator applied to the weight
`w(z) = (1+|x|²)^{-m/2} e^{-λ|v|²}`. -/
noncomputable def trkA4_LstarW (m lam ν : ℝ) (E : ℝ → Pos → Pos) (s : ℝ) (z : Phase) : ℝ :=
  (m * inner ℝ z.2 z.1 / (1 + ‖z.1‖ ^ 2)
      + 2 * lam * inner ℝ (E s z.1) z.2
      + ν * (4 * lam ^ 2 * ‖z.2‖ ^ 2 - 6 * lam)) * trkA4_w m lam z

/-- Pointwise domination of the adjoint weight coefficient by `C (1+|v|²) w`. -/
lemma trkA4_abs_LstarW_le {m lam ν C₀ : ℝ} (hm : 0 ≤ m) (hlam : 0 ≤ lam)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hC0 : 0 ≤ C₀)
    {E : ℝ → Pos → Pos} (s : ℝ) (hEb : ∀ x : Pos, ‖E s x‖ ≤ C₀) (z : Phase) :
    |trkA4_LstarW m lam ν E s z| ≤
      (m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam) *
        ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by
  have hw_nn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
  set x : Pos := z.1
  set v : Pos := z.2
  have hnorm_nn : 0 ≤ ‖v‖ := norm_nonneg v
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  -- bound the three coefficient terms
  have hinner1 : |inner ℝ v x| ≤ ‖v‖ * ‖x‖ :=
    abs_real_inner_le_norm v x
  have hfrac : ‖x‖ / (1 + ‖x‖ ^ 2) ≤ 1 / 2 := by
    have hsq : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith
  have hterm1 : |m * inner ℝ v x / (1 + ‖x‖ ^ 2)| ≤ (m / 2) * (1 + ‖v‖ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg hm, abs_of_pos (by positivity : 0 < 1 + ‖x‖ ^ 2)]
    have h1 : |inner ℝ v x| / (1 + ‖x‖ ^ 2) ≤ ‖v‖ * (1 / 2) := by
      calc |inner ℝ v x| / (1 + ‖x‖ ^ 2)
          ≤ (‖v‖ * ‖x‖) / (1 + ‖x‖ ^ 2) := by
              exact div_le_div_of_nonneg_right hinner1 (by positivity)
        _ = ‖v‖ * (‖x‖ / (1 + ‖x‖ ^ 2)) := by ring
        _ ≤ ‖v‖ * (1 / 2) := mul_le_mul_of_nonneg_left hfrac hnorm_nn
    have h2 : ‖v‖ ≤ (1 + ‖v‖ ^ 2) / 2 := by
      have hsq : 0 ≤ (‖v‖ - 1) ^ 2 := sq_nonneg _
      nlinarith
    calc m * |inner ℝ v x| / (1 + ‖x‖ ^ 2)
        = m * (|inner ℝ v x| / (1 + ‖x‖ ^ 2)) := by ring
      _ ≤ m * (‖v‖ * (1 / 2)) := mul_le_mul_of_nonneg_left h1 hm
      _ ≤ m * ((1 + ‖v‖ ^ 2) / 2) := by
            apply mul_le_mul_of_nonneg_left _ hm
            nlinarith
      _ = (m / 2) * (1 + ‖v‖ ^ 2) := by ring
  have hterm2 : |2 * lam * inner ℝ (E s x) v| ≤ (lam * C₀) * (1 + ‖v‖ ^ 2) := by
    have hE := hEb x
    have hinner : |inner ℝ (E s x) v| ≤ C₀ * ‖v‖ := by
      calc |inner ℝ (E s x) v| ≤ ‖E s x‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ C₀ * ‖v‖ := mul_le_mul_of_nonneg_right hE hnorm_nn
    have h2v : 2 * ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by
      have hsq : 0 ≤ (‖v‖ - 1) ^ 2 := sq_nonneg _
      nlinarith
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hlam]
    have hcoef : 0 ≤ 2 * lam * C₀ := by positivity
    calc 2 * lam * |inner ℝ (E s x) v|
        ≤ 2 * lam * (C₀ * ‖v‖) := by
            apply mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = lam * C₀ * (2 * ‖v‖) := by ring
      _ ≤ lam * C₀ * (1 + ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2v (by positivity)
  have hterm3 : |ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam)| ≤
      (4 * lam ^ 2 + 6 * lam) * (1 + ‖v‖ ^ 2) := by
    have htri : |4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam| ≤
        4 * lam ^ 2 * ‖v‖ ^ 2 + 6 * lam := by
      calc |4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam|
          ≤ |4 * lam ^ 2 * ‖v‖ ^ 2| + |6 * lam| := abs_sub _ _
        _ = 4 * lam ^ 2 * ‖v‖ ^ 2 + 6 * lam := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [abs_mul, abs_of_nonneg hν0]
    calc ν * |4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam|
        ≤ 1 * (4 * lam ^ 2 * ‖v‖ ^ 2 + 6 * lam) := by
            exact mul_le_mul hν1 htri (abs_nonneg _) (by norm_num)
      _ = 4 * lam ^ 2 * ‖v‖ ^ 2 + 6 * lam := by ring
      _ ≤ (4 * lam ^ 2 + 6 * lam) * (1 + ‖v‖ ^ 2) := by
            have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
            nlinarith [mul_nonneg (show 0 ≤ 4 * lam ^ 2 by positivity) hv2,
              mul_nonneg (show 0 ≤ 6 * lam by positivity) hv2]
  -- combine the three bounds
  have hcoef_abs : |m * inner ℝ v x / (1 + ‖x‖ ^ 2)
      + 2 * lam * inner ℝ (E s x) v
      + ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam)| ≤
      (m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam) * (1 + ‖v‖ ^ 2) := by
    calc |m * inner ℝ v x / (1 + ‖x‖ ^ 2)
          + 2 * lam * inner ℝ (E s x) v
          + ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam)|
        ≤ |m * inner ℝ v x / (1 + ‖x‖ ^ 2)|
            + |2 * lam * inner ℝ (E s x) v|
            + |ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam)| := by
          calc _ ≤ |m * inner ℝ v x / (1 + ‖x‖ ^ 2) + 2 * lam * inner ℝ (E s x) v|
                + |ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam)| := abs_add_le _ _
            _ ≤ |m * inner ℝ v x / (1 + ‖x‖ ^ 2)|
                + |2 * lam * inner ℝ (E s x) v|
                + |ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam)| := by
                gcongr
                exact abs_add_le _ _
      _ ≤ (m / 2) * (1 + ‖v‖ ^ 2) + (lam * C₀) * (1 + ‖v‖ ^ 2)
            + (4 * lam ^ 2 + 6 * lam) * (1 + ‖v‖ ^ 2) := by
          gcongr
      _ = (m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam) * (1 + ‖v‖ ^ 2) := by ring
  have hcoef_nn : 0 ≤ m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam := by
    have h1 : 0 ≤ m / 2 := by linarith
    have h2 : 0 ≤ lam * C₀ := mul_nonneg hlam hC0
    have h3 : 0 ≤ 4 * lam ^ 2 := by positivity
    have h4 : 0 ≤ 6 * lam := by positivity
    linarith
  unfold trkA4_LstarW
  rw [abs_mul, abs_of_nonneg hw_nn]
  calc |m * inner ℝ v x / (1 + ‖x‖ ^ 2)
        + 2 * lam * inner ℝ (E s x) v
        + ν * (4 * lam ^ 2 * ‖v‖ ^ 2 - 6 * lam)| * trkA4_w m lam z
      ≤ ((m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam) * (1 + ‖v‖ ^ 2)) *
          trkA4_w m lam z :=
        mul_le_mul_of_nonneg_right hcoef_abs hw_nn
    _ = (m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam) *
          ((1 + ‖v‖ ^ 2) * trkA4_w m lam z) := by ring

end VPFPChaos.Tracking.A4

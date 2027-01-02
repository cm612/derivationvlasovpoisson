module

public import VPFPChaos.Tracking.Core.Kolm.TaylorGen
public import VPFPChaos.Tracking.Core.Kolm.GaussMoments

/-!
# Pointwise error of the second-order velocity-kick expansion

For `g` of class `C³` with uniform bounds `K` on its derivatives of orders `1, 2, 3`, and a
displacement `z + (a + h • b + R)`, the error of the polynomial expansion
`g z + Dg a + h Dg b + ½ D²g(a,a) + (h/2)(D²g(a,b) + D²g(b,a)) + (h²/2) D²g(b,b)` is bounded by
`(K/6)‖D‖³ + K‖R‖ + K‖a + h•b‖‖R‖ + (K/2)‖R‖²` with `D = a + h•b + R`
(`trkCK_err_bound`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open MeasureTheory

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The bilinear form of the second derivative is bounded by its norm. -/
lemma trkCK_bil_le {M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Φ) ℝ} {K : ℝ}
    (hM : ‖M‖ ≤ K) (u v : Φ) : ‖trkCK_bil M u v‖ ≤ K * ‖u‖ * ‖v‖ := by
  rw [trkCK_bil_apply]
  have h1 := ContinuousMultilinearMap.le_opNorm M ![u, v]
  rw [Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  calc ‖M ![u, v]‖ ≤ ‖M‖ * (‖u‖ * ‖v‖) := h1
    _ ≤ K * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = K * ‖u‖ * ‖v‖ := by ring

/-- The pointwise Taylor error of the second-order velocity-kick expansion. -/
lemma trkCK_err_bound {g : Φ → ℝ} {K : ℝ} (hg : ContDiff ℝ 3 g)
    (h1 : ∀ y : Φ, ‖iteratedFDeriv ℝ 1 g y‖ ≤ K) (h2 : ∀ y : Φ, ‖iteratedFDeriv ℝ 2 g y‖ ≤ K)
    (h3 : ∀ y : Φ, ‖iteratedFDeriv ℝ 3 g y‖ ≤ K) (z a b R : Φ) (h : ℝ) :
    |g (z + (a + h • b + R)) - g z - (fderiv ℝ g z a + h * fderiv ℝ g z b +
        (1 / 2 : ℝ) * trkCK_bil (iteratedFDeriv ℝ 2 g z) a a +
        (h / 2) * (trkCK_bil (iteratedFDeriv ℝ 2 g z) a b + trkCK_bil (iteratedFDeriv ℝ 2 g z) b a) +
        (h ^ 2 / 2) * trkCK_bil (iteratedFDeriv ℝ 2 g z) b b)| ≤
      (K / 6) * ‖a + h • b + R‖ ^ 3 + K * ‖R‖ + K * ‖a + h • b‖ * ‖R‖ + (K / 2) * ‖R‖ ^ 2 := by
  set M := iteratedFDeriv ℝ 2 g z with hMdef
  set B := trkCK_bil M with hBdef
  set D0 := a + h • b with hD0
  set D := D0 + R with hD
  have hT := trkCK_taylor2 hg h3 z (a + h • b + R)
  have e2 : iteratedFDeriv ℝ 2 g z ![a + h • b + R, a + h • b + R] = B D D := by
    rw [hBdef, trkCK_bil_apply]
  have hfD : fderiv ℝ g z (a + h • b + R) = fderiv ℝ g z a + h * fderiv ℝ g z b + fderiv ℝ g z R := by
    rw [map_add, map_add, map_smul, smul_eq_mul]
  have hBD : B D D = B a a + h * B a b + h * B b a + h ^ 2 * B b b +
      (B D0 R + B R D0 + B R R) := by
    have hD0e : B D0 D0 = B a a + h * B a b + h * B b a + h ^ 2 * B b b := by
      rw [hD0]
      simp [map_add, map_smul, smul_eq_mul]
      ring
    have hDexp : B D D = B D0 D0 + (B D0 R + B R D0 + B R R) := by
      rw [hD]
      simp [map_add, map_smul, smul_eq_mul]
      ring
    rw [hDexp, hD0e]
  have hTay : |g (z + D) - g z - fderiv ℝ g z D - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g z ![D, D]| ≤
      (K / 6) * ‖D‖ ^ 3 := by
    have := hT
    rw [← hMdef, show a + h • b + R = D from rfl] at this
    exact this
  have hRl : ‖fderiv ℝ g z‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one]
    exact h1 z
  have hM2 : ‖M‖ ≤ K := h2 z
  have hdR : |fderiv ℝ g z R| ≤ K * ‖R‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm (fderiv ℝ g z) R).trans
      (mul_le_mul_of_nonneg_right hRl (norm_nonneg _))
  have hBD0R : |B D0 R| ≤ K * ‖D0‖ * ‖R‖ := by
    rw [← Real.norm_eq_abs]; exact trkCK_bil_le hM2 D0 R
  have hBRD0 : |B R D0| ≤ K * ‖R‖ * ‖D0‖ := by
    rw [← Real.norm_eq_abs]; exact trkCK_bil_le hM2 R D0
  have hBRR : |B R R| ≤ K * ‖R‖ * ‖R‖ := by
    rw [← Real.norm_eq_abs]; exact trkCK_bil_le hM2 R R
  have hDlin : fderiv ℝ g z D = fderiv ℝ g z a + h * fderiv ℝ g z b + fderiv ℝ g z R := hfD
  have hMe : iteratedFDeriv ℝ 2 g z ![D, D] = B D D := e2
  have key : g (z + (a + h • b + R)) - g z - (fderiv ℝ g z a + h * fderiv ℝ g z b +
        (1 / 2 : ℝ) * B a a + (h / 2) * (B a b + B b a) + (h ^ 2 / 2) * B b b) =
      (g (z + D) - g z - fderiv ℝ g z D - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g z ![D, D]) +
        fderiv ℝ g z R + (1 / 2 : ℝ) * (B D0 R + B R D0 + B R R) := by
    rw [hMe, hDlin, hBD]
    have hzD : z + (a + h • b + R) = z + D := rfl
    rw [hzD]
    ring
  rw [key]
  have t1 := abs_add_three (g (z + D) - g z - fderiv ℝ g z D - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g z ![D, D])
    (fderiv ℝ g z R) ((1 / 2 : ℝ) * (B D0 R + B R D0 + B R R))
  have t2 : |(1 / 2 : ℝ) * (B D0 R + B R D0 + B R R)| ≤
      (K * ‖D0‖ * ‖R‖ + K * ‖R‖ * ‖D0‖ + K * ‖R‖ * ‖R‖) / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := (abs_add_three (B D0 R) (B R D0) (B R R))
    nlinarith [this, hBD0R, hBRD0, hBRR]
  have hDR : ‖D‖ = ‖a + h • b + R‖ := rfl
  nlinarith [hTay, hdR, t1, t2, sq_nonneg ‖R‖]

end VPFPChaos.Tracking.Core

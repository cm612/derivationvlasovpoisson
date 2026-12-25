module

public import ChaosF.Section3.Proofs.MxG1D

/-! # Part F, Section 3: real arithmetic for `mx_gs_a4` (FILE MxG1FA, prefix `mx_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Real arithmetic for the annulus `pw ≤ ‖x‖ ≤ 2pw`. -/
lemma mx_a4_realA {a b d e f Lg Γ t r P X ε nY U c F0 F1 F2 G0 G1 G2 H0 H1 H2 K0 K1 K2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hLg : 0 ≤ Lg)
    (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hrc : r ^ 2 = c) (htr : t * r ≤ 1) (hP : 0 < P)
    (hPX : P ≤ X) (hε : 0 < ε) (hX : 0 ≤ X) (hY : 0 ≤ nY) (hnY : nY ≤ 2 * t)
    (hU : U ≤ 4 * f * Lg * t / (ε + X))
    (hF0 : F0 ≤ b * nY / P) (hF1 : F1 ≤ b * nY / P * r) (hF2 : F2 ≤ b * nY / P * c)
    (hG0 : G0 ≤ Lg * (d * Γ * r)) (hG1 : G1 ≤ Lg * (d * Γ * r ^ 2))
    (hG2 : G2 ≤ Lg * (d * Γ * r ^ 3))
    (hH0 : H0 ≤ a) (hH1 : H1 ≤ a * r) (hH2 : H2 ≤ a * c)
    (hK0 : K0 ≤ U * (d * Γ * r)) (hK1 : K1 ≤ U * (d * Γ * r ^ 2))
    (hK2 : K2 ≤ U * (e * Γ * t * c ^ 2))
    (hF0n : 0 ≤ F0) (hF1n : 0 ≤ F1) (hF2n : 0 ≤ F2) (hG0n : 0 ≤ G0) (hG1n : 0 ≤ G1)
    (hG2n : 0 ≤ G2) (hH0n : 0 ≤ H0) (hH1n : 0 ≤ H1) (hH2n : 0 ≤ H2) (hK0n : 0 ≤ K0)
    (hK1n : 0 ≤ K1) (hK2n : 0 ≤ K2) (hU0 : 0 ≤ U) :
    F0 * G2 + 2 * (F1 * G1) + F2 * G0 + (H0 * K2 + 2 * (H1 * K1) + H2 * K0) ≤
      (8 * b * d + 4 * a * f * (e + 3 * d)) * Lg * Γ * c / P := by
  have hcn : 0 ≤ c := hrc ▸ sq_nonneg r
  have hbP : 0 ≤ b * nY / P := div_nonneg (mul_nonneg hb hY) hP.le
  have hA1 : F0 * G2 ≤ b * nY / P * (Lg * (d * Γ * r ^ 3)) :=
    mul_le_mul hF0 hG2 hG2n hbP
  have hA2 : F1 * G1 ≤ b * nY / P * r * (Lg * (d * Γ * r ^ 2)) :=
    mul_le_mul hF1 hG1 hG1n (mul_nonneg hbP hr)
  have hA3 : F2 * G0 ≤ b * nY / P * c * (Lg * (d * Γ * r)) :=
    mul_le_mul hF2 hG0 hG0n (mul_nonneg hbP hcn)
  have hAeq : b * nY / P * (Lg * (d * Γ * r ^ 3)) + 2 * (b * nY / P * r * (Lg * (d * Γ * r ^ 2))) +
      b * nY / P * c * (Lg * (d * Γ * r)) = 4 * (b * nY / P) * Lg * d * Γ * r ^ 3 := by
    rw [← hrc]; ring
  have hz : nY * r ^ 3 ≤ 2 * c := by
    calc nY * r ^ 3 ≤ (2 * t) * r ^ 3 := mul_le_mul_of_nonneg_right hnY (pow_nonneg hr 3)
      _ = 2 * ((t * r) * r ^ 2) := by ring
      _ ≤ 2 * (1 * r ^ 2) := by gcongr
      _ = 2 * c := by rw [one_mul, hrc]
  have hk : 0 ≤ 4 * b * Lg * d * Γ / P := div_nonneg (by positivity) hP.le
  have hNA : 4 * (b * nY / P) * Lg * d * Γ * r ^ 3 ≤ 8 * b * d * Lg * Γ * c / P := by
    calc 4 * (b * nY / P) * Lg * d * Γ * r ^ 3 = (4 * b * Lg * d * Γ / P) * (nY * r ^ 3) := by ring
      _ ≤ (4 * b * Lg * d * Γ / P) * (2 * c) := mul_le_mul_of_nonneg_left hz hk
      _ = 8 * b * d * Lg * Γ * c / P := by ring
  have hB1 : H0 * K2 ≤ a * (U * (e * Γ * t * c ^ 2)) := mul_le_mul hH0 hK2 hK2n ha
  have hB2 : H1 * K1 ≤ a * r * (U * (d * Γ * r ^ 2)) := mul_le_mul hH1 hK1 hK1n (mul_nonneg ha hr)
  have hB3 : H2 * K0 ≤ a * c * (U * (d * Γ * r)) := mul_le_mul hH2 hK0 hK0n (mul_nonneg ha hcn)
  have hBeq : a * (U * (e * Γ * t * c ^ 2)) + 2 * (a * r * (U * (d * Γ * r ^ 2))) +
      a * c * (U * (d * Γ * r)) = a * U * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3) := by
    rw [← hrc]; ring
  have hY0 : 0 ≤ e * t * c ^ 2 + 3 * d * r ^ 3 := by positivity
  have hUP : U ≤ 4 * f * Lg * t / P :=
    hU.trans (div_le_div_of_nonneg_left (by positivity) hP (by linarith))
  have hNB1 : a * U * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3) ≤
      4 * a * f * Lg * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3) * t / P := by
    have hconst : 0 ≤ a * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3) := by positivity
    calc a * U * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3) = (a * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3)) * U := by ring
      _ ≤ (a * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3)) * (4 * f * Lg * t / P) :=
          mul_le_mul_of_nonneg_left hUP hconst
      _ = 4 * a * f * Lg * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3) * t / P := by ring
  have ht2 : t ^ 2 * c ≤ 1 := by
    have h1 : t ^ 2 * c = (t * r) ^ 2 := by rw [← hrc]; ring
    rw [h1]
    exact pow_le_one₀ (mul_nonneg ht hr) htr
  have hT1 : t ^ 2 * c ^ 2 ≤ c := by
    calc t ^ 2 * c ^ 2 = c * (t ^ 2 * c) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left ht2 hcn
      _ = c := mul_one c
  have hT2 : t * r ^ 3 ≤ c := by
    calc t * r ^ 3 = (t * r) * r ^ 2 := by ring
      _ ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right htr (sq_nonneg r)
      _ = c := by rw [one_mul, hrc]
  have hT : e * t * c ^ 2 * t + 3 * d * r ^ 3 * t ≤ (e + 3 * d) * c := by
    have h1 : e * (t ^ 2 * c ^ 2) ≤ e * c := mul_le_mul_of_nonneg_left hT1 he
    have h2 : 3 * d * (t * r ^ 3) ≤ 3 * d * c := mul_le_mul_of_nonneg_left hT2 (by positivity)
    linarith [h1, h2]
  have hNB2 : 4 * a * f * Lg * Γ * (e * t * c ^ 2 + 3 * d * r ^ 3) * t / P ≤
      4 * a * f * (e + 3 * d) * Lg * Γ * c / P := by
    apply div_le_div_of_nonneg_right _ hP.le
    have hw : 0 ≤ 4 * a * f * Lg * Γ := by positivity
    linarith [mul_le_mul_of_nonneg_left hT hw]
  have hNB : H0 * K2 + 2 * (H1 * K1) + H2 * K0 ≤ 4 * a * f * (e + 3 * d) * Lg * Γ * c / P := by
    linarith [hB1, hB2, hB3, hBeq, hNB1, hNB2]
  have hsplit : (8 * b * d + 4 * a * f * (e + 3 * d)) * Lg * Γ * c / P =
      8 * b * d * Lg * Γ * c / P + 4 * a * f * (e + 3 * d) * Lg * Γ * c / P := by ring
  rw [hsplit]
  linarith [hA1, hA2, hA3, hAeq, hNA, hNB]

/-- Real arithmetic for the inner region `‖x‖ < pw`. -/
lemma mx_a4_realB {a e f Lg Γ t c W ε X H0 K2 U : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hLg : 0 ≤ Lg) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (hcn : 0 ≤ c) (hcW : c * W ^ 2 ≤ 1) (hε : 0 < ε)
    (hX : 0 ≤ X) (hW : 0 < W) (hH0 : H0 ≤ a) (hH0n : 0 ≤ H0) (hK2 : K2 ≤ U * (e * Γ * t * c ^ 2))
    (hK2n : 0 ≤ K2) (hU : U ≤ 4 * f * Lg * t / (ε + X)) :
    H0 * K2 ≤ 4 * a * e * f * Lg * Γ * (t ^ 2 * c / W ^ 2 / (ε + X)) := by
  have h1 : H0 * K2 ≤ a * K2 := mul_le_mul_of_nonneg_right hH0 hK2n
  have h2 : a * K2 ≤ a * (U * (e * Γ * t * c ^ 2)) := mul_le_mul_of_nonneg_left hK2 ha
  have h3 : U * (e * Γ * t * c ^ 2) ≤ (4 * f * Lg * t / (ε + X)) * (e * Γ * t * c ^ 2) :=
    mul_le_mul_of_nonneg_right hU (by positivity)
  have h3' := mul_le_mul_of_nonneg_left h3 ha
  have h4 : t ^ 2 * c ^ 2 ≤ t ^ 2 * c / W ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hcW (by positivity : (0:ℝ) ≤ t ^ 2 * c)
    linarith
  have h5 : 4 * a * e * f * Lg * Γ * (t ^ 2 * c ^ 2) / (ε + X) ≤
      4 * a * e * f * Lg * Γ * (t ^ 2 * c / W ^ 2) / (ε + X) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
  have h6 : a * ((4 * f * Lg * t / (ε + X)) * (e * Γ * t * c ^ 2)) =
      4 * a * e * f * Lg * Γ * (t ^ 2 * c ^ 2) / (ε + X) := by ring
  have h7 : 4 * a * e * f * Lg * Γ * (t ^ 2 * c / W ^ 2) / (ε + X) =
      4 * a * e * f * Lg * Γ * (t ^ 2 * c / W ^ 2 / (ε + X)) := by ring
  linarith [h1, h2, h3', h5, h6, h7]

end ChaosF.Proofs

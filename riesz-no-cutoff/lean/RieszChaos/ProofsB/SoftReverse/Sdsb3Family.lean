module

public import RieszChaos.ProofsB.SoftReverse.Sdsb2Dev

/-! # Item (6), step B3: decay of the deviation bound along the family (prefix `sdsb_`)

With `d_N = N^(-σ)`, `ℓ_N = log(1/d_N) = σ log N` and `γ = min ((1-3σ)/4) (1/80)`, the bound of `sdsb_dev`
(with any fixed constants) tends to `0`: the three terms `N^γ N^(-1/2) d^(-3/2)`, `N^γ N⁻¹ d⁻³`,
`N^γ N^(-1/2)` are at most `N^(-(1-3σ)/4)`, and `(1+ℓ)⁴ ≤ C N^((1-3σ)/8)`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdsb_softCut_pow (σ : ℝ) (N : ℕ) (hN : 1 ≤ N) (p : ℝ) :
    softCutoffScale σ N ^ p = (N : ℝ) ^ (-σ * p) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold softCutoffScale
  rw [← Real.rpow_mul hNpos.le]

lemma sdsb_softLog (σ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    softLogScale σ N = σ * Real.log N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold softLogScale softCutoffScale
  rw [one_div, Real.rpow_neg hNpos.le, inv_inv, Real.log_rpow hNpos]

/-- The rate of the family: `(1+ℓ)⁴ N^γ (N^(-1/2) d^(-3/2) + N⁻¹ d⁻³ + N^(-1/2))` tends to `0` for `γ ≤ (1-3σ)/4`. -/
theorem sdsb_family_tendsto (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ < 1 / 3) (Tm K η : ℝ)
    (hTm : 0 ≤ Tm) (hK : 0 ≤ K) (hη : 0 < η) :
    Tendsto (fun N : ℕ => η⁻¹ * (Tm * ((N : ℝ) ^ (min ((1 - 3 * σ) / 4) (1 / 80)) *
        (K * (1 + softLogScale σ N) ^ 4 * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
          + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))))))
      atTop (𝓝 0) := by
  have hδpos : 0 < (1 - 3 * σ) / 4 := by linarith
  set δ : ℝ := (1 - 3 * σ) / 4 with hδ
  have hγle : min δ (1 / 80) ≤ δ := min_le_left _ _
  have hγ0 : 0 ≤ min δ (1 / 80) := le_min hδpos.le (by norm_num)
  set ε : ℝ := δ / 8 with hε
  have hεpos : 0 < ε := div_pos hδpos (by norm_num)
  set C0 : ℝ := (1 + σ / ε) ^ 4 with hC0
  have hC00 : 0 ≤ C0 := pow_nonneg (by have := div_nonneg hσ0.le hεpos.le; linarith) 4
  set M : ℝ := η⁻¹ * Tm * K * 3 * C0 with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hη.le) hTm) hK) (by norm_num)) hC00
  -- the bound for `N ≥ 2`
  have key : ∀ N : ℕ, 2 ≤ N →
      η⁻¹ * (Tm * ((N : ℝ) ^ (min δ (1 / 80)) *
        (K * (1 + softLogScale σ N) ^ 4 * ((N : ℝ) ^ (-1 / 2 : ℝ) * softCutoffScale σ N ^ (-3 / 2 : ℝ)
          + (N : ℝ)⁻¹ * softCutoffScale σ N ^ (-3 : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ))))) ≤
        M * (N : ℝ) ^ (-(δ / 2)) := by
    intro N hN2
    have hN1 : 1 ≤ N := by omega
    have hn1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [sdsb_softLog σ N hN1, sdsb_softCut_pow σ N hN1, sdsb_softCut_pow σ N hN1]
    have hnpos' : (0 : ℝ) < N := by linarith
    set n : ℝ := (N : ℝ) with hn
    have hn1 : (1 : ℝ) ≤ n := hn1'
    have hnpos : (0 : ℝ) < n := hnpos'
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hP : (1 + σ * Real.log n) ^ 4 ≤ C0 * n ^ (δ / 2) := by
      have hle : Real.log n ≤ n ^ ε / ε := Real.log_le_rpow_div hnpos.le hεpos
      have hpow1 : 1 ≤ n ^ ε := Real.one_le_rpow hn1 hεpos.le
      have hstep : 1 + σ * Real.log n ≤ (1 + σ / ε) * n ^ ε := by
        have h1 : σ * Real.log n ≤ σ * (n ^ ε / ε) := mul_le_mul_of_nonneg_left hle hσ0.le
        have h2 : σ * (n ^ ε / ε) = σ / ε * n ^ ε := by ring
        have h3 : 0 ≤ σ / ε := div_nonneg hσ0.le hεpos.le
        nlinarith [mul_le_mul_of_nonneg_left hpow1 h3]
      have hl0 : 0 ≤ 1 + σ * Real.log n := by nlinarith
      have h4 := pow_le_pow_left₀ hl0 hstep 4
      have he : (n ^ ε) ^ 4 = n ^ (δ / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        congr 1
        rw [hε]
        push_cast
        ring
      calc (1 + σ * Real.log n) ^ 4 ≤ ((1 + σ / ε) * n ^ ε) ^ 4 := h4
        _ = C0 * n ^ (δ / 2) := by rw [mul_pow, he, hC0]
    -- the three power terms
    have hT1 : n ^ (min δ (1 / 80)) * (n ^ (-1 / 2 : ℝ) * n ^ (-σ * (-3 / 2 : ℝ))) ≤ n ^ (-δ) := by
      rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      linarith [hγle]
    have hT2 : n ^ (min δ (1 / 80)) * (n⁻¹ * n ^ (-σ * (-3 : ℝ))) ≤ n ^ (-δ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      linarith [hγle]
    have hT3 : n ^ (min δ (1 / 80)) * n ^ (-1 / 2 : ℝ) ≤ n ^ (-δ) := by
      rw [← Real.rpow_add hnpos]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      linarith [hγle]
    have hS : n ^ (min δ (1 / 80)) * (n ^ (-1 / 2 : ℝ) * n ^ (-σ * (-3 / 2 : ℝ))
        + n⁻¹ * n ^ (-σ * (-3 : ℝ)) + n ^ (-1 / 2 : ℝ)) ≤ 3 * n ^ (-δ) := by
      have hsplit : n ^ (min δ (1 / 80)) * (n ^ (-1 / 2 : ℝ) * n ^ (-σ * (-3 / 2 : ℝ))
          + n⁻¹ * n ^ (-σ * (-3 : ℝ)) + n ^ (-1 / 2 : ℝ)) =
          n ^ (min δ (1 / 80)) * (n ^ (-1 / 2 : ℝ) * n ^ (-σ * (-3 / 2 : ℝ)))
          + n ^ (min δ (1 / 80)) * (n⁻¹ * n ^ (-σ * (-3 : ℝ)))
          + n ^ (min δ (1 / 80)) * n ^ (-1 / 2 : ℝ) := by ring
      rw [hsplit]
      linarith [hT1, hT2, hT3]
    have hSnn : 0 ≤ n ^ (min δ (1 / 80)) * (n ^ (-1 / 2 : ℝ) * n ^ (-σ * (-3 / 2 : ℝ))
        + n⁻¹ * n ^ (-σ * (-3 : ℝ)) + n ^ (-1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hnpos.le _) (add_nonneg (add_nonneg
        (mul_nonneg (Real.rpow_nonneg hnpos.le _) (Real.rpow_nonneg hnpos.le _))
        (mul_nonneg (inv_nonneg.2 hnpos.le) (Real.rpow_nonneg hnpos.le _)))
        (Real.rpow_nonneg hnpos.le _))
    have hKP : 0 ≤ η⁻¹ * Tm * K := mul_nonneg (mul_nonneg (inv_nonneg.2 hη.le) hTm) hK
    have hb : 0 ≤ η⁻¹ * Tm * K * (C0 * n ^ (δ / 2)) :=
      mul_nonneg hKP (mul_nonneg hC00 (Real.rpow_nonneg hnpos.le _))
    have hfin : n ^ (δ / 2) * n ^ (-δ) = n ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    calc η⁻¹ * (Tm * (n ^ (min δ (1 / 80)) * (K * (1 + σ * Real.log n) ^ 4 *
            (n ^ (-1 / 2 : ℝ) * n ^ (-σ * (-3 / 2 : ℝ)) + n⁻¹ * n ^ (-σ * (-3 : ℝ))
              + n ^ (-1 / 2 : ℝ)))))
        = η⁻¹ * Tm * K * (1 + σ * Real.log n) ^ 4 *
          (n ^ (min δ (1 / 80)) * (n ^ (-1 / 2 : ℝ) * n ^ (-σ * (-3 / 2 : ℝ))
            + n⁻¹ * n ^ (-σ * (-3 : ℝ)) + n ^ (-1 / 2 : ℝ))) := by ring
      _ ≤ η⁻¹ * Tm * K * (C0 * n ^ (δ / 2)) * (3 * n ^ (-δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hKP) hS hSnn hb
      _ = M * n ^ (-(δ / 2)) := by
          rw [hM]
          calc η⁻¹ * Tm * K * (C0 * n ^ (δ / 2)) * (3 * n ^ (-δ))
              = η⁻¹ * Tm * K * 3 * C0 * (n ^ (δ / 2) * n ^ (-δ)) := by ring
            _ = η⁻¹ * Tm * K * 3 * C0 * n ^ (-(δ / 2)) := by rw [hfin]
  -- squeeze
  have hlim : Tendsto (fun N : ℕ => M * (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN1 : 1 ≤ N := by omega
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hnp : (0 : ℝ) < N := by linarith
    rw [sdsb_softLog σ N hN1, sdsb_softCut_pow σ N hN1, sdsb_softCut_pow σ N hN1]
    have hl : 0 ≤ 1 + σ * Real.log N := by
      have := Real.log_nonneg hn1
      nlinarith
    have hsum : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (-σ * (-3 / 2 : ℝ))
        + (N : ℝ)⁻¹ * (N : ℝ) ^ (-σ * (-3 : ℝ)) + (N : ℝ) ^ (-1 / 2 : ℝ) :=
      add_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hnp.le _) (Real.rpow_nonneg hnp.le _))
        (mul_nonneg (inv_nonneg.2 hnp.le) (Real.rpow_nonneg hnp.le _))) (Real.rpow_nonneg hnp.le _)
    exact mul_nonneg (inv_nonneg.2 hη.le) (mul_nonneg hTm (mul_nonneg (Real.rpow_nonneg hnp.le _)
      (mul_nonneg (mul_nonneg hK (pow_nonneg hl 4)) hsum)))
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    exact key N hN2

end RieszChaos.ProofsB

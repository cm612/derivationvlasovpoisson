module

public import VPFPChaos.Tracking.H3.FluxExt

/-!
# M6: total H3 flux norm bound from the `c`-part and exterior bounds

Combines the exact `B Y_k` bound for `Jc`, the exterior `Y_{k+1}` projection
bound, and the coefficient-one `L^q` triangle inequality.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.Support

/-- `c`-part flux integrand is integrable under finiteness of the `Y_k` moment. -/
lemma trkH3_m6_c_integrand_integrable
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} (k : ℕ) (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam : ℝ → ℝ) {J : (Fin k → Phase) → Pos} (hJm : Measurable J)
    (hJbound : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      ‖J z‖ ≤ trkH3_B b N *
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z)
    (hYfin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤) :
    Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq2)
  let hd : (Fin k → Phase) → ℝ :=
    trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  have hd_nn : ∀ z, 0 ≤ hd z := fun z => trkSupport_trkH3_hdens_nonneg φ m N b M0 T E
    k hk α u Gfun mfun fIn W Z t s z
  have hd_meas : Measurable hd :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  have hHk_meas : Measurable (trkH3_Hk φ N k) := trkSupport_trkH3_Hk_measurable hφ hN k
  have hEfac_meas : Measurable (fun z : Fin k → Phase =>
      Real.exp (lam s * trkH3_Hk φ N k z)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
  have hFY_meas : Measurable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * hd z) ^ q * trkH3_Wcal m q k z) :=
    (((hEfac_meas.mul hd_meas).pow_const q)).mul (trkH3_m6_Wcal_measurable m q k)
  have hFY_nn : ∀ z, 0 ≤ (Real.exp (lam s * trkH3_Hk φ N k z) * hd z) ^ q *
      trkH3_Wcal m q k z := fun z =>
    mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (hd_nn z)) q)
      (trkH3_m6_Wcal_nonneg m q k z)
  have hFY_int : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * hd z) ^ q * trkH3_Wcal m q k z)
      (volume : Measure (Fin k → Phase)) :=
    trkH3_m6_integrable_of_lintegral_ofReal_ne_top hFY_meas hFY_nn (by simpa [hd] using hYfin)
  have hFJ_meas : Measurable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q * trkH3_Wcal m q k z) :=
    (((hEfac_meas.mul (continuous_norm.measurable.comp hJm)).pow_const q)).mul
      (trkH3_m6_Wcal_measurable m q k)
  have hle : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      ‖(Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q * trkH3_Wcal m q k z‖ ≤
        (trkH3_B b N) ^ q *
          ((Real.exp (lam s * trkH3_Hk φ N k z) * hd z) ^ q * trkH3_Wcal m q k z) := by
    filter_upwards [hJbound] with z hz
    have hE_nn : 0 ≤ Real.exp (lam s * trkH3_Hk φ N k z) := (Real.exp_pos _).le
    have hW_nn : 0 ≤ trkH3_Wcal m q k z := trkH3_m6_Wcal_nonneg m q k z
    have h1 : Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖ ≤
        trkH3_B b N * (Real.exp (lam s * trkH3_Hk φ N k z) * hd z) := by
      calc _ ≤ Real.exp (lam s * trkH3_Hk φ N k z) * (trkH3_B b N * hd z) :=
              mul_le_mul_of_nonneg_left hz hE_nn
        _ = trkH3_B b N * (Real.exp (lam s * trkH3_Hk φ N k z) * hd z) := by ring
    have h2 : (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q ≤
        (trkH3_B b N * (Real.exp (lam s * trkH3_Hk φ N k z) * hd z)) ^ q :=
      pow_le_pow_left₀ (mul_nonneg hE_nn (norm_nonneg _)) h1 q
    have h3 : (trkH3_B b N * (Real.exp (lam s * trkH3_Hk φ N k z) * hd z)) ^ q =
        (trkH3_B b N) ^ q * (Real.exp (lam s * trkH3_Hk φ N k z) * hd z) ^ q :=
      mul_pow _ _ q
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hE_nn (norm_nonneg _)) q) hW_nn)]
    calc (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q * trkH3_Wcal m q k z
        ≤ (trkH3_B b N) ^ q * (Real.exp (lam s * trkH3_Hk φ N k z) * hd z) ^ q *
            trkH3_Wcal m q k z := by
          exact mul_le_mul_of_nonneg_right (h3 ▸ h2) hW_nn
      _ = (trkH3_B b N) ^ q *
          ((Real.exp (lam s * trkH3_Hk φ N k z) * hd z) ^ q * trkH3_Wcal m q k z) := by ring
  exact Integrable.mono' (hFY_int.const_mul ((trkH3_B b N) ^ q))
    hFJ_meas.aestronglyMeasurable hle


/-- Elementary bound `(a+b)^q ≤ 2^q (a^q+b^q)` for `a,b ≥ 0`. -/
lemma trkH3_m6_add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hmax : max a b ≤ 2 * max a b := by
    have h0 : 0 ≤ max a b := le_trans ha (le_max_left a b)
    linarith
  have hsum_le : a + b ≤ 2 * max a b := by
    have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith
  have hpow_max : (a + b) ^ q ≤ (2 * max a b) ^ q :=
    pow_le_pow_left₀ (add_nonneg ha hb) hsum_le q
  have hmax_pow : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (pow_nonneg ha q)
    · rw [max_eq_left hab]
      exact le_add_of_nonneg_right (pow_nonneg hb q)
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := hpow_max
    _ = (2 : ℝ) ^ q * (max a b) ^ q := mul_pow _ _ q
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) :=
        mul_le_mul_of_nonneg_left hmax_pow (pow_nonneg (by norm_num) q)

end VPFPChaos.Tracking.H3

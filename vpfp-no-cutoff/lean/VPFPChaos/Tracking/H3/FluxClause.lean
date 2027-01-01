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

/-- **Total flux norm bound** combining the `c`-part, exterior projection part and
the coefficient-one triangle inequality. -/
theorem trkH3_m6_fluxNorm_total_bound
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (hk1 : k + 1 ≤ n) (i : Fin k) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam : ℝ → ℝ) (hlam : trkH4_lamODE lam T)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x))
    (hYfin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    (hYfin1 : (∫⁻ w : Fin (k + 1) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + 1) w) *
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + 1) w) ∂(volume : Measure (Fin (k + 1) → Phase))) ≠ ⊤)
    (hB_nn : 0 ≤ trkH3_B b N)
    {Cd C : ℝ} (hCd : 0 ≤ Cd) (hC_nn : 0 ≤ C)
    (hCd_le : Cd ≤ C * trkH3_a N)
    (hnhi : (n : ℝ) ≤ (N : ℝ))
    (hdual : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin 1 → Phase,
        ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^
          ((q : ℝ) / ((q : ℝ) - 1)) * trkH3_wtensor m (lam T) 1 y)
        ∂(volume : Measure (Fin 1 → Phase)))
        ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) ≤ ENNReal.ofReal Cd)
    {Jc Jext : (Fin k → Phase) → Pos}
    (hJc_meas : Measurable Jc) (hJext_meas : Measurable Jext)
    (hJc_bound : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      ‖Jc z‖ ≤ trkH3_B b N *
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z)
    (hJext_eq : Jext =ᵐ[volume] trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun
      mfun fIn W Z t s i)
    (hIntJext : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jext z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    trkH3_fluxNorm φ m N q lam s k (fun z => Jc z + Jext z) ≤
      trkH3_B b N * trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s +
        C * trkH3_a N *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hIntJc := trkH3_m6_c_integrand_integrable
    (hφ := hφ) (hN := hN1) (k := k) (hk := hk) (q := q) (hq2 := hq2)
    (lam := lam) (J := Jc) hJc_meas hJc_bound hYfin
  have hIntSum : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z + Jext z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) := by
    have hHk_meas : Measurable (trkH3_Hk φ N k) :=
      trkSupport_trkH3_Hk_measurable hφ hN1 k
    have hEfac_meas : Measurable (fun z : Fin k → Phase =>
        Real.exp (lam s * trkH3_Hk φ N k z)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
    have hmeas : Measurable (fun z : Fin k → Phase =>
        (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z + Jext z‖) ^ q *
          trkH3_Wcal m q k z) :=
      (((hEfac_meas.mul (continuous_norm.measurable.comp (hJc_meas.add hJext_meas))).pow_const q)).mul
        (trkH3_m6_Wcal_measurable m q k)
    let FJc : (Fin k → Phase) → ℝ := fun z =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z‖) ^ q * trkH3_Wcal m q k z
    let FJe : (Fin k → Phase) → ℝ := fun z =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jext z‖) ^ q * trkH3_Wcal m q k z
    have hmaj : Integrable (fun z => (2 : ℝ) ^ q * (FJc z + FJe z))
        (volume : Measure (Fin k → Phase)) :=
      (hIntJc.add hIntJext).const_mul ((2 : ℝ) ^ q)
    refine Integrable.mono' hmaj hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    have hE_nn : 0 ≤ Real.exp (lam s * trkH3_Hk φ N k z) := (Real.exp_pos _).le
    have hW_nn : 0 ≤ trkH3_Wcal m q k z := trkH3_m6_Wcal_nonneg m q k z
    have hnorm_nn : 0 ≤ ‖Jc z + Jext z‖ := norm_nonneg _
    have h1 : Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z + Jext z‖ ≤
        Real.exp (lam s * trkH3_Hk φ N k z) * (‖Jc z‖ + ‖Jext z‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hE_nn
    have h2 : (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z + Jext z‖) ^ q ≤
        (Real.exp (lam s * trkH3_Hk φ N k z) * (‖Jc z‖ + ‖Jext z‖)) ^ q :=
      pow_le_pow_left₀ (mul_nonneg hE_nn hnorm_nn) h1 q
    have h3 : (Real.exp (lam s * trkH3_Hk φ N k z) * (‖Jc z‖ + ‖Jext z‖)) ^ q ≤
        (2 : ℝ) ^ q *
          ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z‖) ^ q +
            (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jext z‖) ^ q) := by
      rw [mul_pow]
      have hbase := trkH3_m6_add_pow_le_two_pow (norm_nonneg (Jc z)) (norm_nonneg (Jext z)) q
      calc (Real.exp (lam s * trkH3_Hk φ N k z)) ^ q * (‖Jc z‖ + ‖Jext z‖) ^ q
          ≤ (Real.exp (lam s * trkH3_Hk φ N k z)) ^ q *
              ((2 : ℝ) ^ q * (‖Jc z‖ ^ q + ‖Jext z‖ ^ q)) :=
            mul_le_mul_of_nonneg_left hbase (pow_nonneg hE_nn q)
        _ = (2 : ℝ) ^ q *
              ((Real.exp (lam s * trkH3_Hk φ N k z)) ^ q * ‖Jc z‖ ^ q +
                (Real.exp (lam s * trkH3_Hk φ N k z)) ^ q * ‖Jext z‖ ^ q) := by ring
        _ = (2 : ℝ) ^ q *
              ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z‖) ^ q +
                (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jext z‖) ^ q) := by
            rw [mul_pow, mul_pow]
    have h4 : (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z + Jext z‖) ^ q *
          trkH3_Wcal m q k z ≤
        (2 : ℝ) ^ q * (FJc z + FJe z) := by
      have h23 : (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z + Jext z‖) ^ q *
            trkH3_Wcal m q k z ≤
          ((2 : ℝ) ^ q *
            ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc z‖) ^ q +
              (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jext z‖) ^ q)) *
            trkH3_Wcal m q k z :=
        le_trans (mul_le_mul_of_nonneg_right h2 hW_nn)
          (mul_le_mul_of_nonneg_right h3 hW_nn)
      refine h23.trans (le_of_eq ?_)
      unfold FJc FJe
      ring
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hE_nn hnorm_nn) q) hW_nn)]
    exact h4
  have htri := trkH3_m6_fluxNorm_add_le
    (hφ := hφ) (hN := hN1) (q := q) (hq2 := hq2) (lam := lam) (s := s) (k := k)
    hJc_meas hJext_meas hIntJc hIntJext hIntSum
  have hc_le := trkH3_m6_fluxNorm_c_bound
    (hφ := hφ) (hN := hN1) (k := k) (hk := hk) (q := q) (hq2 := hq2)
    (lam := lam) (J := Jc) hJc_meas hJc_bound hYfin hB_nn
  have hExt_le := trkH3_m6_fluxNorm_ext_bound
    (hφ := hφ) (hN := hN) (k := k) (hk := hk) (hk1 := hk1) (i := i) (q := q)
    (hq2 := hq2) (lam := lam) (hlam := hlam) (ht := ht) (hs := hs)
    (hA_meas := hA_meas) (hYfin1 := hYfin1) (hCd := hCd) (hdual := by simpa using hdual)
    (J := Jext) hJext_meas hJext_eq hIntJext
  have hY1_nn : 0 ≤ trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
    trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
  have hc_le1 : (((n : ℝ) - (k : ℝ)) / (N : ℝ)) ≤ 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hnk : (0 : ℝ) ≤ (N : ℝ) - (n : ℝ) := by linarith
    rw [div_le_one hNpos]
    linarith
  have hext_le : (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd *
      trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s ≤
      C * trkH3_a N *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
    have hc_nn : 0 ≤ ((n : ℝ) - (k : ℝ)) / (N : ℝ) := by
      have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact div_nonneg (by linarith) hNpos.le
    calc (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
        ≤ ((n : ℝ) - (k : ℝ)) / (N : ℝ) * (C * trkH3_a N) *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCd_le hc_nn) hY1_nn
      _ ≤ 1 * (C * trkH3_a N) *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
          have hCa : 0 ≤ C * trkH3_a N := by
            have ha : 0 < trkH3_a N := by
              unfold trkH3_a
              have hL : 0 < trkH3_L N := by
                unfold trkH3_L
                apply Real.log_pos
                have h1 : (1 : ℝ) < Real.exp 1 := by
                  have := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
                  simpa using this
                linarith [Real.exp_pos 1]
              have hNpos : (0 : ℝ) < (N : ℝ) := by
                exact_mod_cast (by omega : 0 < N)
              exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hL) hNpos) _
            exact mul_nonneg hC_nn ha.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le1 hCa) hY1_nn
      _ = C * trkH3_a N *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by ring
  calc trkH3_fluxNorm φ m N q lam s k (fun z => Jc z + Jext z)
      ≤ trkH3_fluxNorm φ m N q lam s k Jc + trkH3_fluxNorm φ m N q lam s k Jext := htri
    _ ≤ (trkH3_B b N * trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) +
        (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
        add_le_add hc_le hExt_le
    _ ≤ trkH3_B b N * trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s +
        C * trkH3_a N *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
        add_le_add (le_refl _) hext_le

end VPFPChaos.Tracking.H3

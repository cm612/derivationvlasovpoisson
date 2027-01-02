module

public import VPFPChaos.Tracking.H3.Close.ExtNormHelpers
public import VPFPChaos.Tracking.H3.Close.ExtNormAux

/-!
# H3 closing: exterior flux norm residual for the corrected tilted profile

This module discharges `trkH3Close_ExtNormInput` from the finite weighted moments
`trkH3Close_FiniteInput` for the corrected profile `trkH3_m6_extProfile`, whose
integrand contains the weight ratio `exp (α (u s (y 0) - mfun t))`.

The tilt factor is bounded by `e^{2C}` using `|α| ≤ a²`, the pointwise bound for
`m_t` from `trkA4_Ja_bound`, and the uniform backward-test bound
`trkC_backward_bound` for `u`.  The constant `Cext` is chosen after `φ` and before
`b`.  The exterior projection estimate `trkH3M1_extProfile_lintegral_bound` then
absorbs the tilt factor into `Cext`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.A4
open VPFPChaos.Tracking.Core
open VPFPChaos.Tracking.F2

/-! ## Discharging `trkH3Close_ExtNormInput` -/

set_option maxHeartbeats 800000 in
/-- **Exterior norm residual from finite weighted moments**: `trkH3Close_ExtNormInput`
follows from `trkH3Close_FiniteInput` for the corrected tilted profile. -/
theorem trkH3Close_extNormInput_of_finite (hFin : trkH3Close_FiniteInput) :
    trkH3Close_ExtNormInput := by
  intro T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt
  obtain ⟨Can, hCanpos, hAnClause⟩ := trkP3_ANorm_clause_repaired φ hφ
  obtain ⟨Cj, hCj0, hJab⟩ := trkA4_Ja_bound (trkH3M7_mollifier_to_A4 hφ)
  obtain ⟨Cu, hCu0, hCub⟩ := trkC_backward_bound (trkH3M1_mollifier_to_P3 hφ)
  let Ct : ℝ := max Cj Cu
  have hCt_nn : 0 ≤ Ct := le_trans hCj0 (le_max_left _ _)
  let Cext : ℝ := Real.exp (2 * Ct) * max 1 (Can * Can * trkH3Close_extG lam0 T)
  have hCextpos : 0 < Cext :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le one_pos (le_max_left _ _))
  refine ⟨Cext, hCextpos, fun b hb => ?_⟩
  obtain ⟨L0an, hL0an, hAnB⟩ := hAnClause b hb
  obtain ⟨L0f, hL0f, hFinB⟩ :=
    (hFin T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt) b hb
  refine ⟨max L0an L0f, ?_, ?_⟩
  · have h1 : L0an ≤ max L0an L0f := le_max_left _ _
    have h2 : L0f ≤ max L0an L0f := le_max_right _ _
    linarith
  intro N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
    lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf s hs k hk α hα hk1 i
  have hr_an : InRange L0an ν N := trkH3M1_inRange_mono (le_max_left _ _) hrange
  have hr_f : InRange L0f ν N := trkH3M1_inRange_mono (le_max_right _ _) hrange
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hν1 : ν ≤ 1 := hrange.2
  have hν0 : 0 ≤ ν := by
    have hlogpos : (0 : ℝ) < Real.log (Real.exp 1 + (N : ℝ)) := by
      have h1 : (1 : ℝ) < Real.exp 1 := by
        have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
        simpa using h
      apply Real.log_pos
      linarith [Real.exp_pos 1]
    have hroot : (0 : ℝ) ≤ Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg hlogpos.le _
    have hbase : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
    have hexp : 0 < Real.exp ((max L0an L0f) *
        Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) := Real.exp_pos _
    have hprod : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) *
        Real.exp ((max L0an L0f) *
          Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) :=
      mul_pos hbase hexp
    linarith [hrange.1]
  have hq2 : 2 ≤ q := by
    rw [hqeq]
    unfold trkH3_q trkH3_L
    have hlog : (1 : ℝ) < Real.log (Real.exp 1 + (N : ℝ)) := by
      have hlt : Real.exp 1 < Real.exp 1 + (N : ℝ) := by linarith
      have h := Real.log_lt_log (Real.exp_pos 1) hlt
      rwa [Real.log_exp] at h
    have hle : Real.log (Real.exp 1 + (N : ℝ)) ≤
        (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) := Nat.le_ceil _
    have h1 : (1 : ℝ) < (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) :=
      lt_of_lt_of_le hlog hle
    have h2 : 1 < Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) := by exact_mod_cast h1
    omega
  have ha_pos : 0 < trkH3_a N := trkH3_a_pos hN
  have hAn := hAnB N ν hN hr_an q hqeq
  have hlamTpos : 0 < lam T := hlam.1 T ⟨hT.le, le_rfl⟩
  have hlamInv : (lam T)⁻¹ = lam0⁻¹ + 64 * T := trkH3Close_lam_inv_eq hT hlam hlam0eq
  have hAmeas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x) :=
    trkH3M1_A_measurable hφ ha_pos
  have hdual := trkH3Close_dual_bound (φ := φ) hφ hm hN hq2 hlamTpos hlamInv.le
    hCanpos.le hAn.1 i
  let Cd : ℝ := Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ)) * trkH3Close_extG lam0 T
  have hCd_nn : 0 ≤ Cd :=
    mul_nonneg (mul_nonneg hCanpos.le (Real.rpow_nonneg ha_pos.le _))
      (by linarith [trkH3Close_extG_ge_one lam0 T])
  have hYfin1 : (∫⁻ w : Fin (k + 1) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + 1) w) *
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + 1) w) ∂(volume : Measure (Fin (k + 1) → Phase))) ≠ ⊤ :=
    hFinB N ν hN hr_f fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq lam hlam hlam0eq
      t ht u Gfun hB y0 jc0 mfun hu hmf s hs (k + 1) hk1 α hα
  -- Pointwise bounds for `m_t` (from `trkA4_Ja_bound`) and `u` (from `trkC_backward_bound`).
  have hm_bound : ∀ r ∈ Icc (0 : ℝ) T,
      |mfun r| ≤ Ct * (trkH3_a N) ^ (-(2 : ℝ)) := by
    intro r hr
    rw [hmf r hr]
    unfold Interface.trkH3_m
    have hconv : (∫ x : Pos, trkH3_Ja φ (trkH3_a N) y0 x jc0
          ∂(trkH3_rho fIn W γ r)) =
        ∫ x : Pos, trkA4_Ja φ (trkH3_a N) y0 x jc0
          ∂(trkH3_rho fIn W γ r) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact trkH3M7_Ja_eq_trkA4 φ (trkH3_a N) y0 x jc0
    rw [hconv]
    haveI : IsProbabilityMeasure (trkH3_rho fIn W γ r) :=
      trkH3M1_rho_isProbability hD r
    have hbound : ∀ x : Pos,
        ‖trkA4_Ja φ (trkH3_a N) y0 x jc0‖ ≤ Ct * (trkH3_a N) ^ (-(2 : ℝ)) := by
      intro x
      exact (hJab (trkH3_a N) ha_pos y0 x jc0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg ha_pos.le _))
    have hint := norm_integral_le_of_norm_le_const
      (μ := trkH3_rho fIn W γ r)
      (f := fun x : Pos => trkA4_Ja φ (trkH3_a N) y0 x jc0)
      (C := Ct * (trkH3_a N) ^ (-(2 : ℝ)))
      (Filter.Eventually.of_forall hbound)
    simpa [Real.norm_eq_abs, probReal_univ, mul_one] using hint
  have hu_bound : ∀ s' ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      |u s' z| ≤ Ct * (trkH3_a N) ^ (-(2 : ℝ)) := by
    intro s' hs' z
    have htermP : ∀ z : Phase, u t z = trkP3_Ja φ (trkH3_a N) y0 z.1 jc0 := by
      intro z
      rw [hu z]
      exact trkH3M1_Ja_eq_P3 φ (trkH3_a N) y0 z.1 jc0
    have hbu := hCub T C0 ν E hT hν0 hν1 (trkP3_RefData_s2Field hD) hD.E_smooth
      hD.E_deriv_bounded W hD.wiener t ht u Gfun hB (trkH3_a N) ha_pos y0 jc0 htermP
      s' hs' z
    exact hbu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg ha_pos.le _))
  have hα_abs : |α| ≤ (trkH3_a N) ^ 2 := by
    rcases hα with h0 | hpos | hneg
    · rw [h0]
      simpa using sq_nonneg (trkH3_a N)
    · rw [hpos, abs_of_nonneg (sq_nonneg _)]
    · rw [hneg, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hfact : ∀ y : Fin 1 → Phase,
      Real.exp (α * (u s (y 0) - mfun t)) ≤ Real.exp (2 * Ct) := by
    intro y
    exact trkH3M1_tilt_exp_le ha_pos hCt_nn hα_abs (hu_bound s hs (y 0)) (hm_bound t ht)
  have hu_meas : Measurable (u s) := (hB.contDiff_z s hs).continuous.measurable
  have hlin := trkH3M1_extProfile_lintegral_bound (φ := φ) hφ hN k hk hk1 hq2 lam hlam ht hs
    i hAmeas hu_meas hfact hYfin1 hCd_nn hdual
  have hlin_ne_top : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hlin
  have hmeas_ext : Measurable (fun z : Fin k → Phase =>
      trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z) :=
    trkH3M1_extProfile_measurable (φ := φ) (m := m) (N := N) (b := b) (M0 := M0) (T := T)
      (E := E) (n := n) (k := k) hφ hN hk1 α hu_meas i
  have hf_meas : Measurable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) := by
    have hHk : Measurable (trkH3_Hk φ N k) :=
      trkSupport_trkH3_Hk_measurable hφ (by omega : 1 ≤ N) k
    have hexp : Measurable (fun z : Fin k → Phase => Real.exp (lam s * trkH3_Hk φ N k z)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hHk)
    exact ((hexp.mul (continuous_norm.measurable.comp hmeas_ext)).pow_const q).mul
      (trkH3_m6_Wcal_measurable m q k)
  have hf_nn : ∀ z : Fin k → Phase,
      0 ≤ (Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z := fun z =>
    mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) q)
      (trkH3_m6_Wcal_nonneg m q k z)
  have hInt : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) :=
    trkH3_m6_integrable_of_lintegral_ofReal_ne_top hf_meas hf_nn (by simpa using hlin_ne_top)
  have hYnn : 0 ≤ trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
    trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
  have hc_nn : 0 ≤ ((n : ℝ) - (k : ℝ)) / (N : ℝ) := by
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact div_nonneg (by linarith) hNpos.le
  have hc_le1 : (((n : ℝ) - (k : ℝ)) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    have : (n : ℝ) ≤ (N : ℝ) := hnhi
    linarith
  have hflux_le : trkH3_fluxNorm φ m N q lam s k
      (fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z) ≤
      (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * Ct) * Cd *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hflux_eq : ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k
        (fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z)) =
        (∫⁻ z : Fin k → Phase, ENNReal.ofReal
          ((Real.exp (lam s * trkH3_Hk φ N k z) *
            ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
              fIn W Z t s i z‖) ^ q * trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
      exact trkH3_m6_ofReal_fluxNorm_eq_lintegral_fun (φ := φ) (m := m) (N := N) (q := q)
        hq2 lam s k (J := fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z) hInt
    have hRnn : 0 ≤ (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * Ct) * Cd *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
      mul_nonneg (mul_nonneg (mul_nonneg hc_nn (Real.exp_pos (2 * Ct)).le) hCd_nn) hYnn
    have hroot := ENNReal.rpow_le_rpow hlin (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    have hshow : (ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * Ct) * Cd *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s) ^ q) ^
          (1 / (q : ℝ) : ℝ) =
        ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * Ct) * Cd *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s) := by
      rw [← ENNReal.rpow_natCast (ENNReal.ofReal _) q, ← ENNReal.rpow_mul]
      rw [show (q : ℝ) * (1 / (q : ℝ)) = 1 by field_simp]
      rw [ENNReal.rpow_one]
    have hboundOf : ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k
        (fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z)) ≤
        ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * Ct) * Cd *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s) := by
      rw [hflux_eq]
      exact hroot.trans (le_of_eq hshow)
    exact (ENNReal.ofReal_le_ofReal_iff hRnn).mp hboundOf
  have hcd_le : Cd ≤ (Can * Can * trkH3Close_extG lam0 T) * trkH3_a N := by
    have hstep : Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤ Can * (Can * trkH3_a N) :=
      mul_le_mul_of_nonneg_left hAn.2 hCanpos.le
    have hG0 : 0 ≤ trkH3Close_extG lam0 T := by linarith [trkH3Close_extG_ge_one lam0 T]
    calc Cd = Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ)) * trkH3Close_extG lam0 T := rfl
      _ ≤ Can * (Can * trkH3_a N) * trkH3Close_extG lam0 T :=
          mul_le_mul_of_nonneg_right hstep hG0
      _ = (Can * Can * trkH3Close_extG lam0 T) * trkH3_a N := by ring
  have hcoef : (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * Ct) * Cd ≤
      Cext * trkH3_a N := by
    have hE_nn : 0 ≤ Real.exp (2 * Ct) := (Real.exp_pos _).le
    have hM : Can * Can * trkH3Close_extG lam0 T ≤
        max 1 (Can * Can * trkH3Close_extG lam0 T) := le_max_right _ _
    calc (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * Ct) * Cd
        = Real.exp (2 * Ct) * ((((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd) := by ring
      _ ≤ Real.exp (2 * Ct) * ((Can * Can * trkH3Close_extG lam0 T) * trkH3_a N) := by
          refine mul_le_mul_of_nonneg_left ?_ hE_nn
          calc (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd
              ≤ 1 * ((Can * Can * trkH3Close_extG lam0 T) * trkH3_a N) :=
                mul_le_mul hc_le1 hcd_le hCd_nn zero_le_one
            _ = (Can * Can * trkH3Close_extG lam0 T) * trkH3_a N := by rw [one_mul]
      _ ≤ Real.exp (2 * Ct) *
            (max 1 (Can * Can * trkH3Close_extG lam0 T) * trkH3_a N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM ha_pos.le) hE_nn
      _ = Cext * trkH3_a N := by
          unfold Cext
          ring
  have hflux_final : trkH3_fluxNorm φ m N q lam s k
      (fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z) ≤
      Cext * trkH3_a N *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
    refine hflux_le.trans ?_
    exact mul_le_mul_of_nonneg_right hcoef hYnn
  exact ⟨hInt, hflux_final⟩

end VPFPChaos.Tracking.H3Close
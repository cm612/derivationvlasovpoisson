module

public import VPFPChaos.Tracking.H3.Close.TiltFactor
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H3 corrected profile: tilted lower-Lebesgue projection bound

This module adapts the exterior projection estimate to the corrected profile
`trkH3_m6_extProfile`, whose integrand contains the weight ratio
`exp (α (u s (y 0) - mfun t))`.  The dual test function
`Φ z y = ‖A (x_i - y_0)‖ * exp (α (u s (y 0) - mfun t))` is used directly in
`trkSupport_trkH3_projection_Y`; the tilt factor bound
`exp (α (u s (y 0) - mfun t)) ≤ exp (2 C)` multiplies the dual norm by `e^{2C}`.
The resulting lower-Lebesgue estimate bounds the weighted `L^q` integral of the
tilted profile by `e^{2 C q}` times the usual projection bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support

set_option maxHeartbeats 800000 in
/-- **Tilted exterior profile lower-Lebesgue bound.**  With the tilt factor bounded
by `exp (2 C)` and the `L^{q'}(w)` dual norm of the untilted kernel test bounded
by `Cd`, the weighted `L^q` lower integral of the corrected profile at level `k`
is at most `(c · e^{2C} · Cd · Y_{k+1})^q`. -/
lemma trkH3M1_extProfile_lintegral_bound
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (hk1 : k + 1 ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam : ℝ → ℝ) (hlam : trkH4_lamODE lam T)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (i : Fin k)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x))
    (hu_meas : Measurable (u s)) {C : ℝ}
    (hfact : ∀ y : Fin 1 → Phase,
      Real.exp (α * (u s (y 0) - mfun t)) ≤ Real.exp (2 * C))
    (hYfin1 : (∫⁻ w : Fin (k + 1) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + 1) w) *
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + 1) w) ∂(volume : Measure (Fin (k + 1) → Phase))) ≠ ⊤)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdual : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin 1 → Phase,
        ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^
          ((q : ℝ) / ((q : ℝ) - 1)) * trkH3_wtensor m (lam T) 1 y)
        ∂(volume : Measure (Fin 1 → Phase)))
        ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) ≤ ENNReal.ofReal Cd) :
    (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≤
      ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Real.exp (2 * C) * Cd *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s) ^ q := by
  classical
  have hqnat : 0 < q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqnat
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let qp : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hqppos : 0 < qp := div_pos hqpos hqden
  have hqpinvpos : 0 < 1 / qp := one_div_pos.mpr hqppos
  have hw_meas : Measurable (fun t : ℝ => t ^ qp) :=
    (Real.continuous_rpow_const hqppos.le).measurable
  let E2C : ℝ := Real.exp (2 * C)
  have hE2C_nn : 0 ≤ E2C := (Real.exp_pos _).le
  let hd1 : (Fin (k + 1) → Phase) → ℝ := fun w =>
    trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w
  have hd1_nn : ∀ w, 0 ≤ hd1 w := fun w =>
    trkSupport_trkH3_hdens_nonneg φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w
  have hd1_meas : Measurable hd1 :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  let Φt : (Fin k → Phase) → (Fin 1 → Phase) → ℝ := fun z y =>
    trkH3_m6_testPhi φ N k i z y * Real.exp (α * (u s (y 0) - mfun t))
  have hΦ_nn : ∀ z y, 0 ≤ Φt z y := fun z y =>
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hΦ_meas : Measurable (Function.uncurry Φt) := by
    have hy0 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => p.2 0) :=
      (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
    have hExp : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
        Real.exp (α * (u s (p.2 0) - mfun t))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul ((hu_meas.comp hy0).sub measurable_const))
    exact (trkH3_m6_testPhi_measurable N k i hA_meas).mul hExp
  have hwt_nn : ∀ y : Fin 1 → Phase, 0 ≤ trkH3_wtensor m (lam T) 1 y := by
    intro y
    unfold Interface.trkH3_wtensor Interface.trkH3_w
    exact Finset.prod_nonneg fun l _ =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have htest_right : ∀ z : Fin k → Phase,
      Measurable (fun y : Fin 1 → Phase => trkH3_m6_testPhi φ N k i z y) :=
    fun z => trkH3_m6_testPhi_measurable_right N k i hA_meas z
  have hΦz_meas : ∀ z : Fin k → Phase,
      Measurable (fun y : Fin 1 → Phase => Φt z y) := by
    intro z
    have hy0 : Measurable (fun y : Fin 1 → Phase => y 0) :=
      measurable_pi_apply (0 : Fin 1)
    have hExp : Measurable (fun y : Fin 1 → Phase =>
        Real.exp (α * (u s (y 0) - mfun t))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul ((hu_meas.comp hy0).sub measurable_const))
    exact (htest_right z).mul hExp
  have hwt_meas : Measurable (trkH3_wtensor m (lam T) 1) :=
    trkH3_wtensor_measurable m (lam T) 1
  -- The dual norm of the tilted test is bounded by `e^{2C} Cd`.
  have hdual_tilt : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin 1 → Phase,
        ENNReal.ofReal (Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y)
        ∂(volume : Measure (Fin 1 → Phase))) ^ (1 / qp) ≤
        ENNReal.ofReal (E2C * Cd) := by
    intro z
    have hmeas_base : Measurable (fun y : Fin 1 → Phase =>
        ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
          trkH3_wtensor m (lam T) 1 y)) :=
      ENNReal.measurable_ofReal.comp
        ((hw_meas.comp (htest_right z)).mul hwt_meas)
    have hle_lin : (∫⁻ y : Fin 1 → Phase,
          ENNReal.ofReal (Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y)) ≤
        ENNReal.ofReal E2C ^ qp *
          (∫⁻ y : Fin 1 → Phase,
            ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
              trkH3_wtensor m (lam T) 1 y)) := by
      calc (∫⁻ y : Fin 1 → Phase,
            ENNReal.ofReal (Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y))
          ≤ ∫⁻ y : Fin 1 → Phase, ENNReal.ofReal E2C ^ qp *
              ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
                trkH3_wtensor m (lam T) 1 y) := by
            refine lintegral_mono fun y => ?_
            have hΦle : Φt z y ≤ E2C * trkH3_m6_testPhi φ N k i z y := by
              unfold Φt E2C
              calc trkH3_m6_testPhi φ N k i z y *
                    Real.exp (α * (u s (y 0) - mfun t))
                  ≤ trkH3_m6_testPhi φ N k i z y * Real.exp (2 * C) :=
                    mul_le_mul_of_nonneg_left (hfact y) (norm_nonneg _)
                _ = Real.exp (2 * C) * trkH3_m6_testPhi φ N k i z y := mul_comm _ _
            have hpow : Φt z y ^ qp ≤
                (E2C * trkH3_m6_testPhi φ N k i z y) ^ qp :=
              Real.rpow_le_rpow (hΦ_nn z y) hΦle hqppos.le
            have hmul : (E2C * trkH3_m6_testPhi φ N k i z y) ^ qp =
                E2C ^ qp * trkH3_m6_testPhi φ N k i z y ^ qp :=
              Real.mul_rpow hE2C_nn (norm_nonneg _)
            have hfin : Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y ≤
                E2C ^ qp * (trkH3_m6_testPhi φ N k i z y ^ qp *
                  trkH3_wtensor m (lam T) 1 y) := by
              rw [hmul] at hpow
              calc Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y
                  ≤ (E2C ^ qp * trkH3_m6_testPhi φ N k i z y ^ qp) *
                      trkH3_wtensor m (lam T) 1 y :=
                    mul_le_mul_of_nonneg_right hpow (hwt_nn y)
                _ = E2C ^ qp * (trkH3_m6_testPhi φ N k i z y ^ qp *
                      trkH3_wtensor m (lam T) 1 y) := by ring
            calc ENNReal.ofReal (Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y)
                ≤ ENNReal.ofReal (E2C ^ qp *
                    (trkH3_m6_testPhi φ N k i z y ^ qp *
                      trkH3_wtensor m (lam T) 1 y)) :=
                  ENNReal.ofReal_le_ofReal hfin
              _ = ENNReal.ofReal (E2C ^ qp) *
                    ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
                      trkH3_wtensor m (lam T) 1 y) :=
                  ENNReal.ofReal_mul (Real.rpow_nonneg hE2C_nn _)
              _ = ENNReal.ofReal E2C ^ qp *
                    ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
                      trkH3_wtensor m (lam T) 1 y) := by
                  rw [ENNReal.ofReal_rpow_of_nonneg hE2C_nn hqppos.le]
        _ = ENNReal.ofReal E2C ^ qp *
              (∫⁻ y : Fin 1 → Phase,
                ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
                  trkH3_wtensor m (lam T) 1 y)) := by
            rw [lintegral_const_mul (ENNReal.ofReal E2C ^ qp) hmeas_base]
    have hroot := ENNReal.rpow_le_rpow hle_lin hqpinvpos.le
    calc (∫⁻ y : Fin 1 → Phase,
          ENNReal.ofReal (Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y)) ^ (1 / qp)
        ≤ (ENNReal.ofReal E2C ^ qp *
            (∫⁻ y : Fin 1 → Phase,
              ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
                trkH3_wtensor m (lam T) 1 y))) ^ (1 / qp) := hroot
      _ = (ENNReal.ofReal E2C ^ qp) ^ (1 / qp) *
            (∫⁻ y : Fin 1 → Phase,
              ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
                trkH3_wtensor m (lam T) 1 y)) ^ (1 / qp) :=
          ENNReal.mul_rpow_of_nonneg _ _ hqpinvpos.le
      _ = ENNReal.ofReal E2C *
            (∫⁻ y : Fin 1 → Phase,
              ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ qp *
                trkH3_wtensor m (lam T) 1 y)) ^ (1 / qp) := by
          rw [← ENNReal.rpow_mul, show qp * (1 / qp) = 1 by field_simp [hqppos.ne'],
            ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal E2C * ENNReal.ofReal Cd :=
          mul_le_mul_of_nonneg_left (hdual z) bot_le
      _ = ENNReal.ofReal (E2C * Cd) := (ENNReal.ofReal_mul hE2C_nn).symm
  -- Apply the supported projection estimate to the tilted test `Φt`.
  have hproj := trkSupport_trkH3_projection_Y
    (φ := φ) (m := m) (N := N) (b := b) (M0 := M0) (T := T) (E := E)
    (n := n) (k := k) (hk := hk) (j := 1) (hkj := hk1)
    (q := q) (hq2 := hq2) (hq := hqnat) (α := α) (u := u) (Gfun := Gfun)
    (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (lam := lam) (t := t) (s := s)
    hφ hN hlam ht hs hΦ_nn hΦ_meas hYfin1
  let Y : ℝ := trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
  have hY_nn : 0 ≤ Y :=
    trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
  have hproj2 :
      (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin 1 → Phase,
          ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
            hd1 (Fin.append z y) * Φt z y) ∂(volume : Measure (Fin 1 → Phase))) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) ≤
        ENNReal.ofReal (E2C * Cd * Y) := by
    refine hproj.trans ?_
    have hsup : (⨆ z : Fin k → Phase,
        (∫⁻ y : Fin 1 → Phase,
          ENNReal.ofReal (Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y)
          ∂(volume : Measure (Fin 1 → Phase))) ^ (1 / qp)) ≤
        ENNReal.ofReal (E2C * Cd) := iSup_le hdual_tilt
    calc ENNReal.ofReal Y * (⨆ z : Fin k → Phase,
          (∫⁻ y : Fin 1 → Phase,
            ENNReal.ofReal (Φt z y ^ qp * trkH3_wtensor m (lam T) 1 y)
            ∂(volume : Measure (Fin 1 → Phase))) ^ (1 / qp))
        ≤ ENNReal.ofReal Y * ENNReal.ofReal (E2C * Cd) :=
          mul_le_mul_of_nonneg_left hsup bot_le
      _ = ENNReal.ofReal (Y * (E2C * Cd)) := (ENNReal.ofReal_mul hY_nn).symm
      _ = ENNReal.ofReal (E2C * Cd * Y) := by
          congr 1
          ring
  let S : (Fin k → Phase) → ℝ≥0∞ := fun z =>
    ∫⁻ y : Fin 1 → Phase,
      ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
        hd1 (Fin.append z y) * Φt z y) ∂(volume : Measure (Fin 1 → Phase))
  have hAproj_le : (∫⁻ z : Fin k → Phase, S z ^ q *
      ENNReal.ofReal (trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≤
      (ENNReal.ofReal (E2C * Cd * Y)) ^ q := by
    have hpow := ENNReal.rpow_le_rpow hproj2 (le_of_lt hqpos)
    rw [← ENNReal.rpow_mul] at hpow
    have hmul : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp
    rw [hmul, ENNReal.rpow_one, ENNReal.rpow_natCast] at hpow
    exact hpow
  let c : ℝ := ((n : ℝ) - (k : ℝ)) / (N : ℝ)
  have hc_nn : 0 ≤ c := by
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact div_nonneg (by linarith) hN0.le
  -- Pointwise relation between the profile and the tilted projection integrand.
  have hpoint : ∀ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
          ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) ≤
      ENNReal.ofReal c ^ q * S z ^ q * ENNReal.ofReal (trkH3_Wcal m q k z) := by
    intro z
    let Ef : ℝ := Real.exp (lam s * trkH3_Hk φ N k z)
    have hEf_nn : 0 ≤ Ef := (Real.exp_pos _).le
    have hg_meas : Measurable (fun y : Fin 1 → Phase =>
        hd1 (Fin.append z y) * Φt z y) := by
      have happ : Measurable (fun y : Fin 1 → Phase => Fin.append z y) :=
        (trkH3_append_measurable k 1).comp (measurable_const.prodMk measurable_id)
      exact (hd1_meas.comp happ).mul (hΦz_meas z)
    have hg_nn : ∀ y : Fin 1 → Phase, 0 ≤ hd1 (Fin.append z y) * Φt z y :=
      fun y => mul_nonneg (hd1_nn _) (hΦ_nn z y)
    have h1point : ENNReal.ofReal (Ef *
        ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
          ∂(volume : Measure (Fin 1 → Phase))) ≤ S z := by
      have hrewrite : Ef * ∫ y : Fin 1 → Phase,
            hd1 (Fin.append z y) * Φt z y ∂(volume : Measure (Fin 1 → Phase)) =
          ∫ y : Fin 1 → Phase, Ef * (hd1 (Fin.append z y) * Φt z y)
            ∂(volume : Measure (Fin 1 → Phase)) :=
        (integral_const_mul Ef (fun y => hd1 (Fin.append z y) * Φt z y)).symm
      rw [hrewrite]
      have hI := trkH3_m6_ofReal_integral_le_lintegral
        (f := fun y : Fin 1 → Phase => Ef * (hd1 (Fin.append z y) * Φt z y))
        (measurable_const.mul hg_meas) (fun y => mul_nonneg hEf_nn (hg_nn y))
      refine hI.trans ?_
      unfold S Ef
      refine lintegral_mono fun y => ?_
      rw [show Real.exp (lam s * trkH3_Hk φ N k z) *
            (hd1 (Fin.append z y) * Φt z y) =
          Real.exp (lam s * trkH3_Hk φ N k z) * hd1 (Fin.append z y) * Φt z y by ring]
    have hprof := trkH3_m6_extProfile_norm_le φ m N b M0 T E k hk1 α
      (by omega : 1 ≤ N) u Gfun mfun fIn W Z t s i z
    have hprof' : ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖ ≤
        c * ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
          ∂(volume : Measure (Fin 1 → Phase)) := by
      have hcongr : (∫ y : Fin 1 → Phase,
            (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
              (Fin.append z y) * Real.exp (α * (u s (y 0) - mfun t))) *
              ‖trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖
            ∂(volume : Measure (Fin 1 → Phase))) =
          ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
            ∂(volume : Measure (Fin 1 → Phase)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        unfold Φt trkH3_m6_testPhi
        ring
      refine hprof.trans (mul_le_mul_of_nonneg_left (le_of_eq hcongr) hc_nn)
    have hEfprof : Ef *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖ ≤
        c * (Ef * ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
          ∂(volume : Measure (Fin 1 → Phase))) := by
      calc Ef * ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖
          ≤ Ef * (c * ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
              ∂(volume : Measure (Fin 1 → Phase))) :=
            mul_le_mul_of_nonneg_left hprof' hEf_nn
        _ = c * (Ef * ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
              ∂(volume : Measure (Fin 1 → Phase))) := by ring
    have h1 : ENNReal.ofReal (Ef *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ≤
        ENNReal.ofReal c * S z := by
      calc ENNReal.ofReal (Ef *
            ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖)
          ≤ ENNReal.ofReal (c * (Ef *
              ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
                ∂(volume : Measure (Fin 1 → Phase)))) := ENNReal.ofReal_le_ofReal hEfprof
        _ = ENNReal.ofReal c * ENNReal.ofReal (Ef *
              ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * Φt z y
                ∂(volume : Measure (Fin 1 → Phase))) := by
            rw [ENNReal.ofReal_mul hc_nn]
        _ ≤ ENNReal.ofReal c * S z := mul_le_mul_of_nonneg_left h1point bot_le
    have hpow1 := pow_le_pow_left' h1 q
    have hEfprof_nn : 0 ≤ Ef *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖ :=
      mul_nonneg hEf_nn (norm_nonneg _)
    calc ENNReal.ofReal ((Ef *
          ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z)
        = ENNReal.ofReal ((Ef *
            ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q) *
          ENNReal.ofReal (trkH3_Wcal m q k z) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hEfprof_nn q)]
      _ = (ENNReal.ofReal (Ef *
            ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖)) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z) := by
          rw [ENNReal.ofReal_pow hEfprof_nn]
      _ ≤ (ENNReal.ofReal c * S z) ^ q * ENNReal.ofReal (trkH3_Wcal m q k z) :=
          mul_le_mul_of_nonneg_right hpow1 bot_le
      _ = ENNReal.ofReal c ^ q * S z ^ q * ENNReal.ofReal (trkH3_Wcal m q k z) := by
          rw [mul_pow]
  have hSmeas : Measurable (fun z : Fin k → Phase =>
      S z ^ q * ENNReal.ofReal (trkH3_Wcal m q k z)) := by
    have hS_meas : Measurable S := by
      have hHk_meas : Measurable (trkH3_Hk φ N k) :=
        trkSupport_trkH3_Hk_measurable hφ (by omega : 1 ≤ N) k
      have hExp_meas : Measurable (fun z : Fin k → Phase =>
          Real.exp (lam s * trkH3_Hk φ N k z)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
      have hun : Measurable (Function.uncurry fun (z : Fin k → Phase)
          (y : Fin 1 → Phase) =>
          ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
            hd1 (Fin.append z y) * Φt z y)) := by
        have h1 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
            Real.exp (lam s * trkH3_Hk φ N k p.1)) := hExp_meas.comp measurable_fst
        have h2 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
            hd1 (Fin.append p.1 p.2)) := hd1_meas.comp (trkH3_append_measurable k 1)
        have h3 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
            Φt p.1 p.2) := hΦ_meas
        exact ENNReal.measurable_ofReal.comp ((h1.mul h2).mul h3)
      unfold S
      exact Measurable.lintegral_prod_right (ν := (volume : Measure (Fin 1 → Phase))) hun
    exact (hS_meas.pow_const q).mul
      (ENNReal.measurable_ofReal.comp (trkH3_m6_Wcal_measurable m q k))
  calc (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
          ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
          trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase)))
      ≤ ∫⁻ z : Fin k → Phase, ENNReal.ofReal c ^ q * S z ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase)) :=
        lintegral_mono hpoint
    _ = ∫⁻ z : Fin k → Phase, ENNReal.ofReal c ^ q *
          (S z ^ q * ENNReal.ofReal (trkH3_Wcal m q k z))
          ∂(volume : Measure (Fin k → Phase)) := by
        refine lintegral_congr fun z => ?_
        ring
    _ = ENNReal.ofReal c ^ q * ∫⁻ z : Fin k → Phase, S z ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase)) :=
        lintegral_const_mul (ENNReal.ofReal c ^ q) hSmeas
    _ ≤ ENNReal.ofReal c ^ q * (ENNReal.ofReal (E2C * Cd * Y)) ^ q :=
        mul_le_mul_of_nonneg_left hAproj_le bot_le
    _ = (ENNReal.ofReal c * ENNReal.ofReal (E2C * Cd * Y)) ^ q := by rw [mul_pow]
    _ = ENNReal.ofReal (c * (E2C * Cd * Y)) ^ q := by
        rw [← ENNReal.ofReal_mul hc_nn]
    _ = ENNReal.ofReal (c * E2C * Cd * Y) ^ q := by
        congr 1
        ring

end VPFPChaos.Tracking.H3Close

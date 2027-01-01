module

public import VPFPChaos.Tracking.A4.GradientL1
public import VPFPChaos.Tracking.A4.UniformBackward
public import VPFPChaos.Tracking.A4.UniformGradientL1
public import VPFPChaos.Tracking.A4.BackwardLipschitz
public import VPFPChaos.Tracking.A4.A4Arithmetic

/-!
# A4 support: the `g₁` estimate of `eq:back`

Interpolating the sharp weighted `L¹` gradient bound
(`trkA4_lintegral_G_mul_weight_le`) with the uniform sup bound
(`trkA4_G_norm_le_h`) and the arithmetic bounds of `A4Arithmetic.lean` gives the first
`g_j` estimate of `eq:back`:
`g₁ = ‖ |G| ‖_{L^{q'}(w)} ≤ C (t-s) L` for `N ≥ 2`, with `C` independent of `N` and `a`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- For `x ≥ 0` and `1 ≤ r`, `x^{1/r} ≤ x + 1`. -/
lemma trkA4_rpow_inv_le_add_one {x : ℝ} (hx : 0 ≤ x) {r : ℝ} (hr : 1 ≤ r) :
    x ^ (1 / r) ≤ x + 1 := by
  have hexp_nn : 0 ≤ 1 / r := by positivity
  have hexp_le : 1 / r ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hr
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hx1le : x ≤ 1 := hx1.le
    have hle : x ^ (1 / r) ≤ (1 : ℝ) ^ (1 / r) :=
      Real.rpow_le_rpow hx hx1le hexp_nn
    have hone : (1 : ℝ) ^ (1 / r) = 1 := Real.one_rpow _
    linarith
  · have hle : x ^ (1 / r) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
    rw [Real.rpow_one] at hle
    linarith

/-- Uniform version of the first `eq:back` norm estimate `g₁ ≲ h L`, conditional
on the weighted spatial density statement `trkA4_WeightDensityLipschitz`. -/
theorem trkA4_g1_le_uniform {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    (T C₀ m κ lam : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hlam : 0 < lam)
    (hDens : trkA4_WeightDensityLipschitz) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      ∀ (y : Pos) (k : Fin 3), ∀ (N : ℕ), 2 ≤ N →
        trkA4_g φ (trkA4_a N) W Φ m lam (trkA4_q' N) 1 s t y k ≤
          ENNReal.ofReal (C * ((t - s) * trkA4_L N)) := by
  classical
  have hTle : 0 ≤ T := hT.le
  obtain ⟨CU, hCU0, hGU⟩ := trkA4_G_norm_le_h_uniform hφ T C₀ hTle
  obtain ⟨CE, hCE0, hGE⟩ := trkA4_lintegral_G_mul_weight_le_uniform hφ T C₀ m κ lam
    hT hm hκ hlam hDens
  let CU' : ℝ := CU + 1
  have hCU'pos : 0 < CU' := by dsimp [CU']; linarith
  let CE' : ℝ := CE + 1
  have hCE'pos : 0 < CE' := by dsimp [CE']; linarith
  refine ⟨(CU' + 1) * (CE' + 1) * Real.exp 1, by positivity, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs hst htT y k N hN
  have hGU' : ∀ (a : ℝ), 0 < a → ∀ z : Phase,
      ‖trkA4_G φ a W Φ s t y k z‖ ≤ CU * a ^ (-(3 : ℝ)) * (t - s) := fun a ha z =>
    hGU ν hν.le E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs hst htT y k a ha z
  have hGE' : 0 < t - s → ∀ (a : ℝ), 0 < a →
      (∫⁻ z : Phase,
          ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume) ≤
        ENNReal.ofReal (CE * (t - s) * Real.log (Real.exp 1 + a⁻¹)) := fun hpos a ha =>
    hGE ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs hst htT hpos y k a ha
  -- handle `s = t` separately: then the sup bound forces `G = 0`
  rcases eq_or_lt_of_le hst with hst_eq | hst_lt
  ·
    have hGzero : ∀ z : Phase, trkA4_G φ (trkA4_a N) W Φ s t y k z = 0 := by
      intro z
      have ha := trkA4_a_pos hN
      have hb := hGU' (trkA4_a N) ha z
      have hzero_sub : t - s = 0 := sub_eq_zero.mpr hst_eq.symm
      rw [hzero_sub, mul_zero] at hb
      have hnorm : ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ = 0 :=
        le_antisymm (by simpa using hb) (norm_nonneg _)
      exact norm_eq_zero.mp hnorm
    have hq'pos := trkA4_q'_pos hN
    have hinterm : ∀ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ (1 * trkA4_q' N) *
          trkA4_w m lam z) = 0 := by
      intro z
      rw [hGzero z, norm_zero, show (1 * trkA4_q' N : ℝ) = trkA4_q' N by ring,
        Real.zero_rpow hq'pos.ne', zero_mul, ENNReal.ofReal_zero]
    unfold trkA4_g
    simp_rw [hinterm]
    rw [lintegral_zero]
    have hexp_pos : 0 < 1 / trkA4_q' N := by positivity
    rw [ENNReal.zero_rpow_of_pos hexp_pos]
    have hzero_sub : t - s = 0 := sub_eq_zero.mpr hst_eq.symm
    rw [hzero_sub, zero_mul]
    simp
  -- now `0 < t - s`
  have hpos : 0 < t - s := sub_pos.mpr hst_lt
  let a : ℝ := trkA4_a N
  let L : ℝ := trkA4_L N
  let q : ℝ := (trkA4_q N : ℝ)
  let p : ℝ := trkA4_q' N
  let loga : ℝ := Real.log (Real.exp 1 + a⁻¹)
  have ha : 0 < a := trkA4_a_pos hN
  have hLpos : 0 < L := trkA4_L_pos N
  have hLgt : 1 < L := trkA4_L_gt_one hN
  have hqpos : 0 < q := trkA4_q_pos hN
  have hp_gt : 1 < p := trkA4_q'_gt_one hN
  have hp_ge : 1 ≤ p := hp_gt.le
  have hp_pos : 0 < p := trkA4_q'_pos hN
  have hloga_gt : 1 < loga := by
    have hexp1 : (1 : ℝ) < Real.exp 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    have hinv : 0 < a⁻¹ := inv_pos.mpr ha
    have harg : Real.exp 1 < Real.exp 1 + a⁻¹ := by linarith
    have hlog : Real.log (Real.exp 1) < loga := Real.log_lt_log (Real.exp_pos 1) harg
    simpa [loga] using hlog
  have hloga_le : loga ≤ L := by
    simpa [loga, L, a] using trkA4_log_exp_add_a_inv_le_L hN
  -- sup bound
  let U : ℝ := CU' * a ^ (-(3 : ℝ)) * (t - s)
  have hU_nn : 0 ≤ U := by
    have h1 : 0 ≤ CU' := hCU'pos.le
    have h2 : 0 ≤ a ^ (-(3 : ℝ)) := Real.rpow_nonneg ha.le _
    have h3 : 0 ≤ t - s := hpos.le
    dsimp [U]; positivity
  have hG_le_U : ∀ z : Phase,
      ‖trkA4_G φ a W Φ s t y k z‖ ≤ U := by
    intro z
    have h := hGU' a ha z
    have hCU_le : CU ≤ CU' := by dsimp [CU']; linarith
    have hcoef : CU * a ^ (-(3 : ℝ)) * (t - s) ≤
        CU' * a ^ (-(3 : ℝ)) * (t - s) := by
      have ha3 : 0 ≤ a ^ (-(3 : ℝ)) := Real.rpow_nonneg ha.le _
      have h1 := mul_le_mul_of_nonneg_right hCU_le ha3
      exact mul_le_mul_of_nonneg_right h1 hpos.le
    exact h.trans (by simpa [U] using hcoef)
  have hw_nn : ∀ z : Phase, 0 ≤ trkA4_w m lam z := by
    intro z
    simpa [trkA4_w_eq_trkS2_weight] using trkS2_weight_nonneg m lam z
  have hexp1 : (1 : ℝ) < Real.exp 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  -- weighted L1 bound
  have hL1 : (∫⁻ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume) ≤
      ENNReal.ofReal (CE' * (t - s) * loga) := by
    have h := hGE' hpos a ha
    have hCE_le : CE ≤ CE' := by dsimp [CE']; linarith
    have hle : CE * (t - s) * Real.log (Real.exp 1 + a⁻¹) ≤
        CE' * (t - s) * loga := by
      dsimp [loga]
      have h1 := mul_le_mul_of_nonneg_right hCE_le hpos.le
      exact mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by
        have : 0 < a⁻¹ := inv_pos.mpr ha
        linarith [Real.exp_pos 1, hexp1]))
    exact h.trans (ENNReal.ofReal_le_ofReal hle)
  -- pointwise interpolation
  have hpoint : ∀ z : Phase,
      ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) * trkA4_w m lam z) ≤
        ENNReal.ofReal (U ^ (p - 1)) *
          ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) := by
    intro z
    have hx_nn : 0 ≤ ‖trkA4_G φ a W Φ s t y k z‖ := norm_nonneg _
    have hxU := hG_le_U z
    have hpow := trkA4_rpow_le_const_mul_of_le hx_nn hxU hp_ge
    have hpow' : ‖trkA4_G φ a W Φ s t y k z‖ ^ p ≤
        U ^ (p - 1) * ‖trkA4_G φ a W Φ s t y k z‖ := hpow
    have hmul : ‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) * trkA4_w m lam z ≤
        (U ^ (p - 1) * ‖trkA4_G φ a W Φ s t y k z‖) * trkA4_w m lam z := by
      rw [show (1 * p : ℝ) = p by ring]
      exact mul_le_mul_of_nonneg_right hpow' (hw_nn z)
    have hnn1 : 0 ≤ U ^ (p - 1) := Real.rpow_nonneg hU_nn _
    have hnn2 : 0 ≤ ‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z :=
      mul_nonneg hx_nn (hw_nn z)
    calc ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) * trkA4_w m lam z)
        ≤ ENNReal.ofReal ((U ^ (p - 1)) *
            (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) * trkA4_w m lam z
              ≤ (U ^ (p - 1) * ‖trkA4_G φ a W Φ s t y k z‖) * trkA4_w m lam z := hmul
            _ = U ^ (p - 1) * (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) := by ring
      _ = ENNReal.ofReal (U ^ (p - 1)) *
            ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) :=
          ENNReal.ofReal_mul hnn1
  have hint_le : (∫⁻ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) *
          trkA4_w m lam z) ∂volume) ≤
      ENNReal.ofReal (U ^ (p - 1) * (CE' * (t - s) * loga)) := by
    calc (∫⁻ z : Phase,
          ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) *
            trkA4_w m lam z) ∂volume)
        ≤ ∫⁻ z : Phase, ENNReal.ofReal (U ^ (p - 1)) *
            ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (U ^ (p - 1)) *
            (∫⁻ z : Phase,
              ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (U ^ (p - 1)) *
            ENNReal.ofReal (CE' * (t - s) * loga) := by
          gcongr
      _ = ENNReal.ofReal (U ^ (p - 1) * (CE' * (t - s) * loga)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hU_nn _)]
  -- raise to `1/p` and simplify the exponents
  have hg_def : trkA4_g φ a W Φ m lam p 1 s t y k =
      (∫⁻ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) *
          trkA4_w m lam z) ∂volume) ^ (1 / p) := rfl
  rw [hg_def]
  have hraise : (∫⁻ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) *
          trkA4_w m lam z) ∂volume) ^ (1 / p) ≤
      (ENNReal.ofReal (U ^ (p - 1) * (CE' * (t - s) * loga))) ^ (1 / p) :=
    ENNReal.rpow_le_rpow hint_le (by positivity)
  have hof : (ENNReal.ofReal (U ^ (p - 1) * (CE' * (t - s) * loga))) ^ (1 / p) =
      ENNReal.ofReal ((U ^ (p - 1) * (CE' * (t - s) * loga)) ^ (1 / p)) := by
    have hnn : 0 ≤ U ^ (p - 1) * (CE' * (t - s) * loga) := by
      have h1 : 0 ≤ U ^ (p - 1) := Real.rpow_nonneg hU_nn _
      have h2 : 0 ≤ CE' * (t - s) * loga := by
        have h1 : 0 ≤ CE' * (t - s) := mul_nonneg hCE'pos.le hpos.le
        have h2 : 0 ≤ loga := by linarith [hloga_gt]
        exact mul_nonneg h1 h2
      exact mul_nonneg h1 h2
    exact ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)
  -- real arithmetic bound
  have hreal : (U ^ (p - 1) * (CE' * (t - s) * loga)) ^ (1 / p) ≤
      ((CU' + 1) * (CE' + 1) * Real.exp 1) * ((t - s) * L) := by
    have hU_nn' : 0 ≤ U := hU_nn
    have hB_nn : 0 ≤ CE' * (t - s) * loga := by
      have h1 : 0 ≤ CE' * (t - s) := mul_nonneg hCE'pos.le hpos.le
      exact mul_nonneg h1 (by linarith [hloga_gt])
    have hA_nn : 0 ≤ U ^ (p - 1) := Real.rpow_nonneg hU_nn _
    rw [Real.mul_rpow hA_nn hB_nn]
    -- first factor
    have hexp1 : (p - 1) * (1 / p) = 1 / q := by
      have := trkA4_q'_sub_one_mul_inv hN
      dsimp [p, q]
      simpa [one_div] using this
    have hfirst_eq : (U ^ (p - 1)) ^ (1 / p) = U ^ (1 / q) := by
      rw [← Real.rpow_mul hU_nn]
      rw [hexp1]
    have hfirst_U : U ^ (1 / q) = CU' ^ (1 / q) * (t - s) ^ (1 / q) *
        (a ^ (-(3 : ℝ))) ^ (1 / q) := by
      dsimp [U]
      rw [show CU' * a ^ (-(3 : ℝ)) * (t - s) = (CU' * (t - s)) * a ^ (-(3 : ℝ)) by ring]
      rw [Real.mul_rpow (mul_nonneg hCU'pos.le hpos.le)
        (Real.rpow_nonneg ha.le _)]
      rw [Real.mul_rpow hCU'pos.le hpos.le]
    have haexp : (a ^ (-(3 : ℝ))) ^ (1 / q) = a ^ (-(3 : ℝ) / q) := by
      rw [← Real.rpow_mul ha.le]
      ring_nf
    have ha_le : a ^ (-(3 : ℝ) / q) ≤ Real.exp 1 := by
      simpa [a, q] using trkA4_a_rpow_neg_three_div_q_le hN
    have hCU_le' : CU' ^ (1 / q) ≤ CU' + 1 := by
      have hr : 1 ≤ q := by
        have hq2 : (2 : ℝ) ≤ (trkA4_q N : ℝ) := by
          exact_mod_cast (trkA4_q_ge_two hN)
        dsimp [q]
        linarith
      simpa [one_div] using trkA4_rpow_inv_le_add_one hCU'pos.le (x := CU') (r := q) hr
    -- second factor
    have hsecond_eq : (CE' * (t - s) * loga) ^ (1 / p) =
        CE' ^ (1 / p) * (t - s) ^ (1 / p) * loga ^ (1 / p) := by
      rw [show CE' * (t - s) * loga = (CE' * (t - s)) * loga by ring]
      rw [Real.mul_rpow (mul_nonneg hCE'pos.le hpos.le) (by linarith [hloga_gt])]
      rw [Real.mul_rpow hCE'pos.le hpos.le]
    have hCE_le_p : CE' ^ (1 / p) ≤ CE' + 1 := by
      have hp1 : 1 ≤ p := hp_ge
      simpa [one_div] using trkA4_rpow_inv_le_add_one hCE'pos.le (x := CE') (r := p) hp1
    have hloga_le_p : loga ^ (1 / p) ≤ L := by
      have hexp_p : 1 / p ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hp_ge
      have h1 : loga ^ (1 / p) ≤ loga ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hloga_gt.le hexp_p
      rw [Real.rpow_one] at h1
      exact h1.trans hloga_le
    -- combine the two `h` factors
    have hh_exp : (t - s) ^ (1 / q) * (t - s) ^ (1 / p) = t - s := by
      rw [← Real.rpow_add hpos]
      have hadd : 1 / q + 1 / p = 1 := by
        have h := trkA4_inv_q'_add_inv_q hN
        dsimp [q, p]
        linarith
      rw [hadd, Real.rpow_one]
    have hfactor_bound :
        CU' ^ (1 / q) * (t - s) ^ (1 / q) * a ^ (-(3 : ℝ) / q) *
          (CE' ^ (1 / p) * (t - s) ^ (1 / p) * loga ^ (1 / p)) ≤
        ((CU' + 1) * (CE' + 1) * Real.exp 1) * ((t - s) * L) := by
      have hts_q_nn : 0 ≤ (t - s) ^ (1 / q) := Real.rpow_nonneg hpos.le _
      have hts_p_nn : 0 ≤ (t - s) ^ (1 / p) := Real.rpow_nonneg hpos.le _
      have ha_nn : 0 ≤ a ^ (-(3 : ℝ) / q) := Real.rpow_nonneg ha.le _
      have hCU_nn : 0 ≤ CU' ^ (1 / q) := Real.rpow_nonneg hCU'pos.le _
      have hCE_nn : 0 ≤ CE' ^ (1 / p) := Real.rpow_nonneg hCE'pos.le _
      have hlog_nn : 0 ≤ loga ^ (1 / p) := Real.rpow_nonneg (by linarith [hloga_gt]) _
      have h1 : CU' ^ (1 / q) * (t - s) ^ (1 / q) * a ^ (-(3 : ℝ) / q) ≤
          (CU' + 1) * (t - s) ^ (1 / q) * Real.exp 1 := by
        have hcomb : CU' ^ (1 / q) * a ^ (-(3 : ℝ) / q) ≤
            (CU' + 1) * Real.exp 1 := by
          exact mul_le_mul hCU_le' ha_le ha_nn (by linarith [hCU'pos])
        calc CU' ^ (1 / q) * (t - s) ^ (1 / q) * a ^ (-(3 : ℝ) / q)
            = (CU' ^ (1 / q) * a ^ (-(3 : ℝ) / q)) * (t - s) ^ (1 / q) := by ring
          _ ≤ ((CU' + 1) * Real.exp 1) * (t - s) ^ (1 / q) :=
              mul_le_mul_of_nonneg_right hcomb hts_q_nn
          _ = (CU' + 1) * (t - s) ^ (1 / q) * Real.exp 1 := by ring
      have h2 : CE' ^ (1 / p) * (t - s) ^ (1 / p) * loga ^ (1 / p) ≤
          (CE' + 1) * (t - s) ^ (1 / p) * L := by
        have hcomb2 : CE' ^ (1 / p) * loga ^ (1 / p) ≤ (CE' + 1) * L := by
          exact mul_le_mul hCE_le_p hloga_le_p hlog_nn (by linarith [hCE'pos])
        calc CE' ^ (1 / p) * (t - s) ^ (1 / p) * loga ^ (1 / p)
            = (CE' ^ (1 / p) * loga ^ (1 / p)) * (t - s) ^ (1 / p) := by ring
          _ ≤ ((CE' + 1) * L) * (t - s) ^ (1 / p) :=
              mul_le_mul_of_nonneg_right hcomb2 hts_p_nn
          _ = (CE' + 1) * (t - s) ^ (1 / p) * L := by ring
      calc CU' ^ (1 / q) * (t - s) ^ (1 / q) * a ^ (-(3 : ℝ) / q) *
            (CE' ^ (1 / p) * (t - s) ^ (1 / p) * loga ^ (1 / p))
          ≤ ((CU' + 1) * (t - s) ^ (1 / q) * Real.exp 1) *
              ((CE' + 1) * (t - s) ^ (1 / p) * L) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (CU' + 1) * (CE' + 1) * Real.exp 1 *
              ((t - s) ^ (1 / q) * (t - s) ^ (1 / p)) * L := by ring
        _ = ((CU' + 1) * (CE' + 1) * Real.exp 1) * ((t - s) * L) := by
            rw [hh_exp]; ring
    calc (U ^ (p - 1)) ^ (1 / p) * (CE' * (t - s) * loga) ^ (1 / p)
        = U ^ (1 / q) * (CE' * (t - s) * loga) ^ (1 / p) := by rw [hfirst_eq]
      _ = (CU' ^ (1 / q) * (t - s) ^ (1 / q) * (a ^ (-(3 : ℝ))) ^ (1 / q)) *
            (CE' ^ (1 / p) * (t - s) ^ (1 / p) * loga ^ (1 / p)) := by
          rw [hfirst_U, hsecond_eq]
      _ = (CU' ^ (1 / q) * (t - s) ^ (1 / q) * a ^ (-(3 : ℝ) / q)) *
            (CE' ^ (1 / p) * (t - s) ^ (1 / p) * loga ^ (1 / p)) := by
          rw [haexp]
      _ ≤ ((CU' + 1) * (CE' + 1) * Real.exp 1) * ((t - s) * L) := hfactor_bound
  calc trkA4_g φ a W Φ m lam p 1 s t y k
      = (∫⁻ z : Phase,
          ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (1 * p) *
            trkA4_w m lam z) ∂volume) ^ (1 / p) := rfl
    _ ≤ (ENNReal.ofReal (U ^ (p - 1) * (CE' * (t - s) * loga))) ^ (1 / p) := hraise
    _ = ENNReal.ofReal ((U ^ (p - 1) * (CE' * (t - s) * loga)) ^ (1 / p)) := hof
    _ ≤ ENNReal.ofReal (((CU' + 1) * (CE' + 1) * Real.exp 1) * ((t - s) * L)) :=
        ENNReal.ofReal_le_ofReal hreal

end VPFPChaos.Tracking.A4

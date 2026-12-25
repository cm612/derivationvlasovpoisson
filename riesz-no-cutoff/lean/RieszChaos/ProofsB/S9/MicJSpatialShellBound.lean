module

public import RieszChaos.ProofsB.S9.MicJSpatialShellMain
public import RieszChaos.ProofsB.N2.N2Scales
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# S9 spatial shell bound: fixed-row estimate and final structure

Proves the fixed-row estimate and discharges `RieszChaos.MicJSpatialShellBound`
from `MicJWeightedAux.lean` uniformly over both sign rows.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Positivity of the `h`-exponent of a sign row. -/
lemma micJ_signRow_h_pos {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 < (row.h : ℝ) := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- For `N ≥ 1`, every S2 radius is at least `N^{-1}`. -/
lemma micJ_inv_N_le_lval {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) :
    (N : ℝ) ^ (-1 : ℝ) ≤ lval := by
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases hrow with rfl | rfl
  · rcases hlval with hl | hl
    · rw [hl]
      unfold signB lengthScale
      exact Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num [scalesRowSubcritical])
    · rw [hl]
      unfold signBPrime lengthScale
      exact Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num [scalesRowSubcritical])
  · rcases hlval with hl | hl
    · rw [hl]
      unfold signB lengthScale
      exact Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num [scalesRowCoulomb])
    · rw [hl]
      unfold signBPrime lengthScale
      exact Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num [scalesRowCoulomb])

/-- Eventual smallness of `signH row N`. -/
lemma micJ_eventually_signH_le {row : ScalesRow} (hrow : IsSignScaleRow row)
    {R : ℝ} (hR0 : 0 < R) :
    ∀ᶠ N : ℕ in atTop, signH row N ≤ R := by
  have hhpos : 0 < (row.h : ℝ) := micJ_signRow_h_pos hrow
  have h := RieszChaos.N2.eventually_mul_rpow_neg_le (p := (row.h : ℝ)) hhpos
    (K := (1 : ℝ)) (u := R) zero_le_one hR0
  filter_upwards [h] with N hN
  simpa [signH, lengthScale] using hN

set_option maxHeartbeats 600000 in
/-- Fixed-row spatial shell bound. -/
theorem micJSpatial_row_bound
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, ∀ ζ : Pos,
          ∫ u in (0 : ℝ)..(signH row N),
            u * (∫ z' : Phase,
              predictionM row N lval
                (position (independentRel flow.Φ s u z z'))
                (velocity (independentRel flow.Φ s u z z')) *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
            ≤ C * (N : ℝ) ^ η := by
  obtain ⟨h0, Cw, hh0pos, hCw0, hshl⟩ :=
    micJ_shl_constants hbase flow hframe hα hrow hd2
  let R : ℝ := min h0 (1 / 4)
  have hR0 : 0 < R := lt_min hh0pos (by norm_num)
  have hR1 : R ≤ 1 := by
    have := min_le_right h0 (1 / 4)
    linarith
  have hRh0 : R ≤ h0 := min_le_left _ _
  have hRBpos : 0 < R / 2 := by positivity
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have hrow_d0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hrow_dhalf : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hrow_hpos : 0 < (row.h : ℝ) := micJ_signRow_h_pos hrow
  let etaS : ℝ := if (row.d : ℝ) = 0 then η / 2 else
    min (η / 2) ((row.d : ℝ) * (row.h : ℝ) / 2)
  have hetaS_pos : 0 < etaS := by
    dsimp [etaS]
    by_cases hd0 : (row.d : ℝ) = 0
    · simp only [if_pos hd0]
      exact half_pos hη
    · simp only [if_neg hd0]
      have hdpos : 0 < (row.d : ℝ) := lt_of_le_of_ne hrow_d0 (Ne.symm hd0)
      exact lt_min (show 0 < η / 2 by positivity)
        (show 0 < (row.d : ℝ) * (row.h : ℝ) / 2 by positivity)
  let Cshell : ℝ := 2 + 1 / (Real.log 2 * etaS)
  have hCshell0 : 0 ≤ Cshell := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden : 0 < Real.log 2 * etaS := mul_pos hl2 hetaS_pos
    dsimp [Cshell]
    positivity
  let KJ : ℝ := 2 * Cw + 16 * Cw * Cshell
  have hKJ0 : 0 ≤ KJ := by
    dsimp [KJ]
    nlinarith [hCw0, hCshell0]
  have hCtail_nn : 0 ≤ 1 + R ^ (-3 + (row.d : ℝ)) := by
    have h := Real.rpow_nonneg hR0.le (-3 + (row.d : ℝ))
    linarith
  let Cbig : ℝ := KJ * (1 / 2 + 2 / η + 1 / (row.d : ℝ)) +
    (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2
  have hinv_d_nn : 0 ≤ 1 / (row.d : ℝ) := div_nonneg zero_le_one hrow_d0
  have hcoef_nn : 0 ≤ 1 / 2 + 2 / η + 1 / (row.d : ℝ) := by
    have : 0 ≤ 2 / η := by positivity
    linarith
  have hCbig_nn : 0 ≤ Cbig := by
    dsimp [Cbig]
    have h1 : 0 ≤ KJ * (1 / 2 + 2 / η + 1 / (row.d : ℝ)) :=
      mul_nonneg hKJ0 hcoef_nn
    have h2 : 0 ≤ (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 := by
      have := mul_nonneg hCtail_nn hKr0
      positivity
    linarith
  refine ⟨Cbig, hCbig_nn, ?_⟩
  filter_upwards [eventually_ge_atTop 1, micJ_eventually_signH_le hrow hR0]
    with N hN1 hhR
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hhsign_pos : 0 < signH row N := signH_pos' row hN1
  have hhsign : 0 ≤ signH row N := hhsign_pos.le
  have hhle1 : signH row N ≤ 1 := by
    have := signH_le_one' row hrow hN1
    exact this
  intro lval hlval s hs z ζ
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN1
    · exact signBPrime_pos' row hN1
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN1
    · exact signBPrime_le_signH row hrow hN1
  have hlR : lval ≤ R := le_trans hlh hhR
  have hlow : (N : ℝ) ^ (-1 : ℝ) ≤ lval :=
    micJ_inv_N_le_lval hrow hN1 hlval
  have hJle : (RieszChaos.N2.shellJ (R / 2) lval : ℝ) ≤ Cshell * (N : ℝ) ^ etaS := by
    have hposR : 0 < R / 2 ∧ 0 < lval := ⟨hRBpos, hlpos⟩
    have hB1 : R / 2 ≤ 1 := by linarith
    have := RieszChaos.N2.shellJ_le_pointwise (B := R / 2) (c := lval) (p := 1)
      (η := etaS) (by norm_num) hetaS_pos hN1 hposR hB1 hlow
    simpa [Cshell] using this
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hKdata := hKr s hsprof ζ
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure f s) := hKdata.1
  have hKbound : ∫ z' : Phase, ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kr :=
    hKdata.2
  have hNetaS : 1 ≤ (N : ℝ) ^ etaS :=
    Real.one_le_rpow hNreal hetaS_pos.le
  have hNeta : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hNreal hη.le
  have hKJle : 2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ) ≤
      KJ * (N : ℝ) ^ etaS := by
    dsimp [KJ]
    have h2 : 2 * Cw ≤ 2 * Cw * (N : ℝ) ^ etaS := by
      nlinarith [hCw0, hNetaS]
    have h16 : 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ) ≤
        16 * Cw * (Cshell * (N : ℝ) ^ etaS) := by
      refine mul_le_mul_of_nonneg_left hJle ?_
      positivity
    calc 2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)
        ≤ 2 * Cw * (N : ℝ) ^ etaS + 16 * Cw * (Cshell * (N : ℝ) ^ etaS) :=
          add_le_add h2 h16
      _ = (2 * Cw + 16 * Cw * Cshell) * (N : ℝ) ^ etaS := by ring
  have htail_le : (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 ≤
      (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 := by
    have hsq : (signH row N) ^ 2 ≤ 1 := by
      have h := pow_le_one₀ (n := 2) hhsign hhle1
      simpa using h
    have hnn : 0 ≤ (1 + R ^ (-3 + (row.d : ℝ))) * Kr := mul_nonneg hCtail_nn hKr0
    nlinarith
  have htail_N : (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 ≤
      (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 * (N : ℝ) ^ η := by
    have hnn : 0 ≤ (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 := by positivity
    nlinarith [hnn, hNeta]
  by_cases hdzero : (row.d : ℝ) = 0
  · -- Coulomb row: `d = 0`
    let B : ℝ := 1 / 2 + Real.log N
    have hB_nn : 0 ≤ B := by
      have hlog : 0 ≤ Real.log N := Real.log_nonneg hNreal
      dsimp [B]; linarith
    have hBbound : ∀ c : ℝ, lval ≤ c →
        c ^ (row.d : ℝ) *
          (∫ u in (0 : ℝ)..(signH row N), u * (c + u) ^ (-2 + (row.d : ℝ))) ≤ B := by
      intro c hc
      have hcpos : 0 < c := lt_of_lt_of_le hlpos hc
      have hinvN : (N : ℝ) ^ (-1 : ℝ) ≤ c := le_trans hlow hc
      have hinvN' : (N : ℝ)⁻¹ ≤ c := by simpa [Real.rpow_neg_one] using hinvN
      have hcinv : c⁻¹ ≤ (N : ℝ) := by
        have := inv_anti₀ (inv_pos.mpr hNpos) hinvN'
        simpa [inv_inv] using this
      have hfrac : signH row N / c ≤ (N : ℝ) := by
        rw [div_eq_mul_inv]
        calc signH row N * c⁻¹ ≤ 1 * (N : ℝ) :=
              mul_le_mul hhle1 hcinv (inv_nonneg.mpr hcpos.le) zero_le_one
          _ = (N : ℝ) := one_mul _
      have hinv := micJ_inv_shell_integral_le hcpos hhsign_pos hNreal hfrac
      have hpow0 : c ^ (row.d : ℝ) = 1 := by rw [hdzero, Real.rpow_zero]
      calc c ^ (row.d : ℝ) *
            (∫ u in (0 : ℝ)..(signH row N), u * (c + u) ^ (-2 + (row.d : ℝ)))
          = ∫ u in (0 : ℝ)..(signH row N), u * (c + u) ^ (-2 : ℝ) := by
              rw [hpow0]
              simp [hdzero]
        _ ≤ 1 / 2 + Real.log N := hinv
        _ = B := rfl
    have hint := micJ_spatial_integral_bound hbase flow hframe hα hrow hN1 hlval hs z ζ
      hh0pos hCw0 hshl hR0 hR1 hRh0 hlR hhR Kr hKr0 hKint hKbound hB_nn hBbound
    have hpoweq : (N : ℝ) ^ etaS = (N : ℝ) ^ (η / 2) := by
      dsimp [etaS]; simp [hdzero]
    have hJmul : (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B ≤
        KJ * ((N : ℝ) ^ (η / 2) * B) := by
      have h := mul_le_mul_of_nonneg_right hKJle hB_nn
      calc (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B
          ≤ (KJ * (N : ℝ) ^ etaS) * B := h
        _ = KJ * ((N : ℝ) ^ (η / 2) * B) := by rw [hpoweq]; ring
    have hlog_le : Real.log N ≤ (N : ℝ) ^ (η / 2) / (η / 2) := by
      refine Real.log_le_rpow_div (le_of_lt hNpos) (by positivity)
    have hpow_le : (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
    have hBprod : (N : ℝ) ^ (η / 2) * B ≤ (1 / 2 + 2 / η) * (N : ℝ) ^ η := by
      have hlogprod : Real.log N * (N : ℝ) ^ (η / 2) ≤ (2 / η) * (N : ℝ) ^ η := by
        have h1 := mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hNpos.le (η / 2))
        have h2 : ((N : ℝ) ^ (η / 2) / (η / 2)) * (N : ℝ) ^ (η / 2) =
            (2 / η) * (N : ℝ) ^ η := by
          rw [div_eq_mul_inv]
          calc (N : ℝ) ^ (η / 2) * (η / 2)⁻¹ * (N : ℝ) ^ (η / 2)
              = (η / 2)⁻¹ * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2)) := by ring
            _ = (η / 2)⁻¹ * (N : ℝ) ^ (η / 2 + η / 2) := by rw [← Real.rpow_add hNpos]
            _ = (η / 2)⁻¹ * (N : ℝ) ^ η := by rw [show η / 2 + η / 2 = η by ring]
            _ = (2 / η) * (N : ℝ) ^ η := by
                rw [show (η / 2)⁻¹ = 2 / η by field_simp]
        calc Real.log N * (N : ℝ) ^ (η / 2)
            ≤ ((N : ℝ) ^ (η / 2) / (η / 2)) * (N : ℝ) ^ (η / 2) := h1
          _ = (2 / η) * (N : ℝ) ^ η := h2
      have hhalf : (1 / 2) * (N : ℝ) ^ (η / 2) ≤ (1 / 2) * (N : ℝ) ^ η := by
        gcongr
      calc (N : ℝ) ^ (η / 2) * B
          = (1 / 2) * (N : ℝ) ^ (η / 2) + Real.log N * (N : ℝ) ^ (η / 2) := by
              dsimp [B]; ring
        _ ≤ (1 / 2) * (N : ℝ) ^ η + (2 / η) * (N : ℝ) ^ η := add_le_add hhalf hlogprod
        _ = (1 / 2 + 2 / η) * (N : ℝ) ^ η := by ring
    have hmain_le : (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B ≤
        KJ * (1 / 2 + 2 / η) * (N : ℝ) ^ η := by
      calc (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B
          ≤ KJ * ((N : ℝ) ^ (η / 2) * B) := hJmul
        _ ≤ KJ * ((1 / 2 + 2 / η) * (N : ℝ) ^ η) :=
            mul_le_mul_of_nonneg_left hBprod hKJ0
        _ = KJ * (1 / 2 + 2 / η) * (N : ℝ) ^ η := by ring
    have htail_N' : (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 ≤
        (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 * (N : ℝ) ^ η :=
      le_trans htail_le htail_N
    calc ∫ u in (0 : ℝ)..(signH row N),
          u * (∫ z' : Phase,
            predictionM row N lval
              (position (independentRel flow.Φ s u z z'))
              (velocity (independentRel flow.Φ s u z z')) *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
        ≤ (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B +
            (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 := hint
      _ ≤ KJ * (1 / 2 + 2 / η) * (N : ℝ) ^ η +
            (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 * (N : ℝ) ^ η :=
          add_le_add hmain_le htail_N'
      _ ≤ Cbig * (N : ℝ) ^ η := by
          dsimp [Cbig]
          have hinv0 : 1 / (row.d : ℝ) = 0 := by rw [hdzero]; norm_num
          rw [hinv0]
          have hKJterm : 0 ≤ KJ * (2 / η) := mul_nonneg hKJ0 (by positivity)
          nlinarith
  · -- subcritical row: `d > 0`
    have hdpos : 0 < (row.d : ℝ) := lt_of_le_of_ne hrow_d0 (Ne.symm hdzero)
    let B : ℝ := (1 / 2 + 1 / (row.d : ℝ)) * (signH row N) ^ (2 * (row.d : ℝ))
    have hB_nn : 0 ≤ B := by
      have hcoef : 0 ≤ 1 / 2 + 1 / (row.d : ℝ) :=
        add_nonneg (by norm_num) (div_nonneg zero_le_one hdpos.le)
      dsimp [B]
      exact mul_nonneg hcoef (Real.rpow_nonneg hhsign _)
    have hBbound : ∀ c : ℝ, lval ≤ c →
        c ^ (row.d : ℝ) *
          (∫ u in (0 : ℝ)..(signH row N), u * (c + u) ^ (-2 + (row.d : ℝ))) ≤ B := by
      intro c hc
      have hcpos : 0 < c := lt_of_lt_of_le hlpos hc
      have h := micJ_rpow_shell_integral_le hdpos hrow_dhalf hcpos hhsign_pos
      simpa [B] using h
    have hint := micJ_spatial_integral_bound hbase flow hframe hα hrow hN1 hlval hs z ζ
      hh0pos hCw0 hshl hR0 hR1 hRh0 hlR hhR Kr hKr0 hKint hKbound hB_nn hBbound
    have hetaS_le : etaS ≤ (row.d : ℝ) * (row.h : ℝ) / 2 := by
      dsimp [etaS]
      rw [if_neg hdzero]
      exact min_le_right _ _
    have hpow_mul_le : (N : ℝ) ^ etaS * (signH row N) ^ (2 * (row.d : ℝ)) ≤ 1 := by
      have hsign : signH row N = (N : ℝ) ^ (-(row.h : ℝ)) := by
        dsimp [signH, lengthScale]
      have h1 : (signH row N) ^ (2 * (row.d : ℝ)) =
          (N : ℝ) ^ ((-(row.h : ℝ)) * (2 * (row.d : ℝ))) := by
        rw [hsign]
        exact (Real.rpow_mul hNpos.le (-(row.h : ℝ)) (2 * (row.d : ℝ))).symm
      rw [h1, ← Real.rpow_add hNpos]
      have hexp_le : etaS + (-(row.h : ℝ)) * (2 * (row.d : ℝ)) ≤ 0 := by
        have hdh : 0 < (row.h : ℝ) * (row.d : ℝ) := mul_pos hrow_hpos hdpos
        nlinarith [hetaS_le, hdh]
      exact Real.rpow_le_one_of_one_le_of_nonpos hNreal hexp_le
    have hJmul : (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B ≤
        KJ * ((1 / 2 + 1 / (row.d : ℝ)) * ((N : ℝ) ^ etaS *
          (signH row N) ^ (2 * (row.d : ℝ)))) := by
      have hcoef : 0 ≤ 1 / 2 + 1 / (row.d : ℝ) :=
        add_nonneg (by norm_num) (div_nonneg zero_le_one hdpos.le)
      have h := mul_le_mul_of_nonneg_right hKJle hB_nn
      calc (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B
          ≤ (KJ * (N : ℝ) ^ etaS) * B := h
        _ = KJ * ((1 / 2 + 1 / (row.d : ℝ)) *
              ((N : ℝ) ^ etaS * (signH row N) ^ (2 * (row.d : ℝ)))) := by
              dsimp [B]; ring
    have hmain_le : (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B ≤
        KJ * (1 / 2 + 1 / (row.d : ℝ)) := by
      have hcoef : 0 ≤ 1 / 2 + 1 / (row.d : ℝ) :=
        add_nonneg (by norm_num) (div_nonneg zero_le_one hdpos.le)
      have hprod_le : (1 / 2 + 1 / (row.d : ℝ)) *
            ((N : ℝ) ^ etaS * (signH row N) ^ (2 * (row.d : ℝ))) ≤
          (1 / 2 + 1 / (row.d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hpow_mul_le hcoef
        simpa using this
      calc (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B
          ≤ KJ * ((1 / 2 + 1 / (row.d : ℝ)) * ((N : ℝ) ^ etaS *
              (signH row N) ^ (2 * (row.d : ℝ)))) := hJmul
        _ ≤ KJ * (1 / 2 + 1 / (row.d : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_le hKJ0
    have hmain_N : KJ * (1 / 2 + 1 / (row.d : ℝ)) ≤
        KJ * (1 / 2 + 1 / (row.d : ℝ)) * (N : ℝ) ^ η := by
      have hcoef : 0 ≤ 1 / 2 + 1 / (row.d : ℝ) :=
        add_nonneg (by norm_num) (div_nonneg zero_le_one hdpos.le)
      have hnn : 0 ≤ KJ * (1 / 2 + 1 / (row.d : ℝ)) := mul_nonneg hKJ0 hcoef
      calc KJ * (1 / 2 + 1 / (row.d : ℝ))
          = KJ * (1 / 2 + 1 / (row.d : ℝ)) * 1 := by ring
        _ ≤ KJ * (1 / 2 + 1 / (row.d : ℝ)) * (N : ℝ) ^ η :=
            mul_le_mul_of_nonneg_left hNeta hnn
    have htail_N' : (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 ≤
        (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 * (N : ℝ) ^ η :=
      le_trans htail_le htail_N
    calc ∫ u in (0 : ℝ)..(signH row N),
          u * (∫ z' : Phase,
            predictionM row N lval
              (position (independentRel flow.Φ s u z z'))
              (velocity (independentRel flow.Φ s u z z')) *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s))
        ≤ (2 * Cw + 16 * Cw * (RieszChaos.N2.shellJ (R / 2) lval : ℝ)) * B +
            (1 + R ^ (-3 + (row.d : ℝ))) * Kr * (signH row N) ^ 2 / 2 := hint
      _ ≤ KJ * (1 / 2 + 1 / (row.d : ℝ)) * (N : ℝ) ^ η +
            (1 + R ^ (-3 + (row.d : ℝ))) * Kr / 2 * (N : ℝ) ^ η :=
          add_le_add (le_trans hmain_le hmain_N) htail_N'
      _ ≤ Cbig * (N : ℝ) ^ η := by
          dsimp [Cbig]
          have hKJterm : 0 ≤ KJ * (2 / η) := mul_nonneg hKJ0 (by positivity)
          nlinarith

/-- **Discharge of `RieszChaos.MicJSpatialShellBound`** (S9, TeX 1590–1596),
uniformly over both sign rows. -/
theorem micJSpatialShellBound_proved
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (hd2 : ∀ row : ScalesRow, IsSignScaleRow row → (row.d : ℝ) ≤ 2 - α) :
    MicJSpatialShellBound α T f flow := by
  constructor
  intro η hη
  obtain ⟨Cs, hCs0, hCsev⟩ :=
    micJSpatial_row_bound hbase flow hframe hα (Or.inl rfl) (hd2 _ (Or.inl rfl)) η hη
  obtain ⟨Cc, hCc0, hCcev⟩ :=
    micJSpatial_row_bound hbase flow hframe hα (Or.inr rfl) (hd2 _ (Or.inr rfl)) η hη
  refine ⟨max Cs Cc, le_max_of_le_left hCs0, ?_⟩
  filter_upwards [hCsev, hCcev] with N hNs hNc
  intro row hrow lval hlval s hs z ζ
  rcases hrow with rfl | rfl
  · have h := hNs lval hlval s hs z ζ
    refine le_trans h ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · have h := hNc lval hlval s hs z ζ
    refine le_trans h ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)


/-- Version of `micJSpatialShellBound_proved` under the paper's exponent range
`1 < α ≤ maxSubcriticalAlpha = 1927/1000`. -/
theorem micJSpatialShellBound_proved_of_maxSubcriticalAlpha
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha) :
    MicJSpatialShellBound α T f flow := by
  have hα : IsRieszExponent α := by
    refine ⟨hα1, ?_⟩
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  refine micJSpatialShellBound_proved hbase flow hframe hα ?_
  intro row hrow
  have hdrow : (row.d : ℝ) ≤ (73 : ℝ) / 1000 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  rw [maxSubcriticalAlpha_eq] at hαmax
  linarith

end RieszChaos

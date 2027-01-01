module

public import VPFPChaos.Tracking.A4.G2AuxSimple
public import VPFPChaos.Tracking.A4.UniformBackward
public import VPFPChaos.Tracking.A4.Interpolation
public import VPFPChaos.Tracking.A4.A4Residuals

/-!
# A4 support: the `g₂` time-integration estimate from the weighted energy bound

Assuming only the weighted space-time `L²` energy input `trkA4_EnergyL2Input` (which
includes measurability in `s`), this file proves the second `g_j` estimate of
`eq:back`: `ν ∫₀ᵗ g₂(s) ds ≤ C a⁻¹`, uniformly in `ν, E, W, Φ, y, k, t, N`.  Only
the first pointwise supremum bound `‖G‖ ≤ C h a⁻³` is used.  The resulting
`(t-s)^{2/q}` factor is integrated with Hölder's inequality, and the powers
`a^{-5/q}`, `ν^{1/q}` and `T^{3/q}` are uniformly bounded.  No logarithmic integral
appears.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Time-integrated `g₂` bound from the weighted `L²` energy estimate. -/
theorem trkA4_g2_integral_le_of_energy (hEn : trkA4_EnergyL2Input) :
    ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
    ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
        ∀ (E : ℝ → Pos → Pos),
          Measurable (fun p : ℝ × Pos => E p.1 p.2) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
        ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
        ∀ (N : ℕ), 2 ≤ N →
        ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
          trkA4_Flow ν T E W Φ →
          ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
            ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
                trkA4_g φ (trkA4_a N) W Φ m lam (trkA4_q' N) 2 s t y k ≤
              ENNReal.ofReal (C * (trkA4_a N)⁻¹) := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  classical
  obtain ⟨CU, hCU0, hU1⟩ := trkA4_G_norm_le_h_uniform hφ T C₀ hT.le
  obtain ⟨CE, hCEpos, hEnB⟩ := hEn T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  let Q : ℝ := (max 1 T) ^ 3
  have hTm_ge1 : (1 : ℝ) ≤ max 1 T := le_max_left _ _
  have hQ_ge1 : 1 ≤ Q := by
    dsimp [Q]
    have h0 : (1 : ℝ) ≤ max 1 T := hTm_ge1
    nlinarith [sq_nonneg (max 1 T - 1)]
  have hQ_nn : 0 ≤ Q := by linarith
  let Cfin : ℝ := (CU ^ 2 + 1) * (CE + 1) * (Q + 1) * Real.exp (5 / 3)
  have hCfin_pos : 0 < Cfin := by
    dsimp [Cfin]
    have h1 : 0 ≤ CU ^ 2 := sq_nonneg CU
    have h2 : 0 ≤ Q + 1 := by linarith
    have h3 : 0 < Real.exp (5 / 3) := Real.exp_pos _
    positivity
  refine ⟨Cfin, hCfin_pos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  let a : ℝ := trkA4_a N
  let p : ℝ := trkA4_q' N
  let q : ℝ := (trkA4_q N : ℝ)
  have ha : 0 < a := trkA4_a_pos hN
  have hq_pos : 0 < q := trkA4_q_pos hN
  have hq_ge1 : 1 ≤ q := by
    dsimp [q]
    have h2 := trkA4_q_ge_two hN
    exact_mod_cast (by omega : 1 ≤ trkA4_q N)
  have hp_gt1 : 1 < p := trkA4_q'_gt_one hN
  have hp_ge1 : 1 ≤ p := hp_gt1.le
  have hp_pos : 0 < p := by linarith
  have hsum : 1 / p + 1 / q = 1 := by
    simpa [p, q] using trkA4_inv_q'_add_inv_q hN
  obtain ⟨hM_ae, hEnergy⟩ :=
    hEnB ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  let M : ℝ → ℝ≥0∞ := fun s =>
    ∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
      ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) ∂volume
  let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((t - s) ^ 2)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
  have hM_ae' : AEMeasurable M μ := by
    simpa [M, μ, a] using hM_ae
  have hEnergy' : ENNReal.ofReal ν * (∫⁻ s, M s ∂μ) ≤ ENNReal.ofReal (CE * a⁻¹) := by
    simpa [M, μ, a] using hEnergy
  have hg_meas : Measurable g := by
    dsimp [g]
    exact ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const 2)
  have hg_ae : AEMeasurable g μ := hg_meas.aemeasurable
  have hw_nn : ∀ z : Phase, 0 ≤ trkA4_w m lam z := by
    intro z
    unfold trkA4_w
    have h1 : 0 ≤ (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg h1 (Real.exp_pos _).le
  let D0 : ℝ := CU ^ (2 / q) * a ^ (-(6 : ℝ) / q)
  have hD0_nn : 0 ≤ D0 := by
    dsimp [D0]
    have h1 : 0 ≤ CU ^ (2 / q) := Real.rpow_nonneg hCU0 _
    have h2 : 0 ≤ a ^ (-(6 : ℝ) / q) := Real.rpow_nonneg ha.le _
    positivity
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      trkA4_g φ a W Φ m lam p 2 s t y k ≤
        ENNReal.ofReal D0 * (M s ^ (1 / p) * g s ^ (1 / q)) := by
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hst : s ≤ t := hs.2
    have hh : 0 ≤ t - s := sub_nonneg.mpr hst
    have hU1s := hU1 ν hν.le E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs0 hst htT y k
    let A : ℝ := CU * a ^ (-(3 : ℝ)) * (t - s)
    have hA_nn : 0 ≤ A := by
      dsimp [A]
      have h1 : 0 ≤ a ^ (-(3 : ℝ)) := Real.rpow_nonneg ha.le _
      positivity
    have hG : ∀ z : Phase, ‖trkA4_G φ a W Φ s t y k z‖ ≤ A := by
      intro z
      exact hU1s a ha z
    have hint := trkA4_g2_interp_of_sup (φ := φ) (a := a) (W := W) (Φ := Φ)
      (m := m) (lam := lam) (q' := p) (s := s) (t := t) (y := y) (k := k)
      (U := A) hA_nn hp_ge1 hw_nn hG
    have hrpow := trkA4_sup_branch_rpow_le (CU := CU) (a := a) (h := t - s)
      (p := p) (q := q) hCU0 ha hh hp_gt1 hq_pos hsum
    have hof_le : ENNReal.ofReal (A ^ (2 * (1 - 1 / p))) ≤
        ENNReal.ofReal (CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) * ((t - s) ^ 2) ^ (1 / q)) :=
      ENNReal.ofReal_le_ofReal hrpow
    have hEq : ENNReal.ofReal (CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) *
          ((t - s) ^ 2) ^ (1 / q)) =
        ENNReal.ofReal D0 * g s ^ (1 / q) := by
      have hD_eq : CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) *
          ((t - s) ^ 2) ^ (1 / q) = D0 * ((t - s) ^ 2) ^ (1 / q) := rfl
      rw [hD_eq, ENNReal.ofReal_mul hD0_nn]
      congr 1
      dsimp [g]
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)]
    calc trkA4_g φ a W Φ m lam p 2 s t y k
        ≤ ENNReal.ofReal (A ^ (2 * (1 - 1 / p))) * M s ^ (1 / p) := hint
      _ ≤ ENNReal.ofReal (CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) *
            ((t - s) ^ 2) ^ (1 / q)) * M s ^ (1 / p) :=
          mul_le_mul_of_nonneg_right hof_le (by positivity)
      _ = ENNReal.ofReal D0 * (M s ^ (1 / p) * g s ^ (1 / q)) := by
          rw [hEq]
          ring
  have hint_le : (∫⁻ s, trkA4_g φ a W Φ m lam p 2 s t y k ∂μ) ≤
      ENNReal.ofReal D0 * (∫⁻ s, M s ^ (1 / p) * g s ^ (1 / q) ∂μ) := by
    have hmono : (∫⁻ s, trkA4_g φ a W Φ m lam p 2 s t y k ∂μ) ≤
        ∫⁻ s, ENNReal.ofReal D0 * (M s ^ (1 / p) * g s ^ (1 / q)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hpt s hs
    calc (∫⁻ s, trkA4_g φ a W Φ m lam p 2 s t y k ∂μ)
        ≤ ∫⁻ s, ENNReal.ofReal D0 * (M s ^ (1 / p) * g s ^ (1 / q)) ∂μ := hmono
      _ = ENNReal.ofReal D0 * (∫⁻ s, M s ^ (1 / p) * g s ^ (1 / q) ∂μ) := by
          rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hHolder := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := M) (g := g)
    hM_ae' hg_ae (p := 1 / p) (q := 1 / q) (by positivity) (by positivity) (by
      linarith [hsum])
  have hIg : (∫⁻ s, g s ∂μ) ≤ ENNReal.ofReal Q := by
    simpa [g, μ, Q] using trkA4_lintegral_sq_sub_le ht0 htT
  have hIg_pow : (∫⁻ s, g s ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (Q + 1) := by
    calc (∫⁻ s, g s ∂μ) ^ (1 / q)
        ≤ (ENNReal.ofReal Q) ^ (1 / q) := ENNReal.rpow_le_rpow hIg (by positivity)
      _ = ENNReal.ofReal (Q ^ (1 / q)) :=
          ENNReal.ofReal_rpow_of_nonneg hQ_nn (by positivity)
      _ ≤ ENNReal.ofReal (Q + 1) :=
          ENNReal.ofReal_le_ofReal (trkA4_g2_rpow_inv_le_add_one hQ_nn (r := q) hq_ge1)
  have hPpow : ENNReal.ofReal ν * (∫⁻ s, M s ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (ν ^ (1 / q) * (CE * a⁻¹) ^ (1 / p)) := by
    have hCEinv_nn : 0 ≤ CE * a⁻¹ := by
      have h1 : 0 ≤ CE := hCEpos.le
      have h2 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
      exact mul_nonneg h1 h2
    have hraise := ENNReal.rpow_le_rpow hEnergy' (by positivity : 0 ≤ (1 : ℝ) / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (1 : ℝ) / p)] at hraise
    have hof_nu : (ENNReal.ofReal ν) ^ (1 / p) = ENNReal.ofReal (ν ^ (1 / p)) :=
      ENNReal.ofReal_rpow_of_nonneg hν.le (by positivity)
    have hof_E : (ENNReal.ofReal (CE * a⁻¹)) ^ (1 / p) =
        ENNReal.ofReal ((CE * a⁻¹) ^ (1 / p)) :=
      ENNReal.ofReal_rpow_of_nonneg hCEinv_nn (by positivity)
    rw [hof_nu, hof_E] at hraise
    have hnu_mul : ENNReal.ofReal (ν ^ (1 / q)) * ENNReal.ofReal (ν ^ (1 / p)) =
        ENNReal.ofReal ν := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ν ^ (1 / q))]
      congr 1
      rw [← Real.rpow_add hν (1 / q) (1 / p)]
      have hsum' : 1 / q + 1 / p = 1 := by linarith [hsum]
      rw [hsum', Real.rpow_one]
    have hstep : ENNReal.ofReal ν * (∫⁻ s, M s ∂μ) ^ (1 / p) =
        ENNReal.ofReal (ν ^ (1 / q)) *
          (ENNReal.ofReal (ν ^ (1 / p)) * (∫⁻ s, M s ∂μ) ^ (1 / p)) := by
      rw [← hnu_mul]
      ring
    rw [hstep]
    calc ENNReal.ofReal (ν ^ (1 / q)) *
          (ENNReal.ofReal (ν ^ (1 / p)) * (∫⁻ s, M s ∂μ) ^ (1 / p))
        ≤ ENNReal.ofReal (ν ^ (1 / q)) * ENNReal.ofReal ((CE * a⁻¹) ^ (1 / p)) := by
          exact mul_le_mul_of_nonneg_left hraise (by positivity)
      _ = ENNReal.ofReal (ν ^ (1 / q) * (CE * a⁻¹) ^ (1 / p)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hν.le _)]
  have hG2_int : (∫⁻ s, trkA4_g φ a W Φ m lam p 2 s t y k ∂μ) ≤
      ENNReal.ofReal D0 * (∫⁻ s, M s ∂μ) ^ (1 / p) * (∫⁻ s, g s ∂μ) ^ (1 / q) := by
    have h1 := mul_le_mul_of_nonneg_left hHolder
      (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal D0)
    calc (∫⁻ s, trkA4_g φ a W Φ m lam p 2 s t y k ∂μ)
        ≤ ENNReal.ofReal D0 * (∫⁻ s, M s ^ (1 / p) * g s ^ (1 / q) ∂μ) := hint_le
      _ ≤ ENNReal.ofReal D0 *
            ((∫⁻ s, M s ∂μ) ^ (1 / p) * (∫⁻ s, g s ∂μ) ^ (1 / q)) := h1
      _ = ENNReal.ofReal D0 * (∫⁻ s, M s ∂μ) ^ (1 / p) *
            (∫⁻ s, g s ∂μ) ^ (1 / q) := by ring
  have ha5 : a ^ (-(5 : ℝ) / q) ≤ Real.exp (5 / 3) := by
    simpa [a, q] using trkA4_a_rpow_neg_five_div_q_le hN
  have hCEinv_nn : 0 ≤ CE * a⁻¹ := by
    have h1 : 0 ≤ CE := hCEpos.le
    have h2 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
    exact mul_nonneg h1 h2
  let X : ℝ := ν ^ (1 / q) * (CE * a⁻¹) ^ (1 / p)
  have hX_nn : 0 ≤ X := by
    dsimp [X]
    exact mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg hCEinv_nn _)
  have hcomb_eq : ENNReal.ofReal D0 * ENNReal.ofReal X * ENNReal.ofReal (Q + 1) =
      ENNReal.ofReal (D0 * X * (Q + 1)) := by
    rw [← ENNReal.ofReal_mul hD0_nn,
      ← ENNReal.ofReal_mul (mul_nonneg hD0_nn hX_nn)]
  have hreal_final : D0 * X * (Q + 1) ≤ Cfin * a⁻¹ := by
    have hb := trkA4_g2_real_final_bound_simple (CU := CU) (CE := CE) (Q := Q)
      (a := a) (ν := ν) (q := q) (p := p) hCU0 hCEpos.le hQ_nn ha hν hν1
      hq_pos hp_gt1 hq_ge1 hp_ge1 hsum ha5
    simpa [D0, X, Cfin, mul_assoc, mul_comm, mul_left_comm] using hb
  have hFinal : ENNReal.ofReal ν * (∫⁻ s, trkA4_g φ a W Φ m lam p 2 s t y k ∂μ) ≤
      ENNReal.ofReal (Cfin * a⁻¹) := by
    calc ENNReal.ofReal ν * (∫⁻ s, trkA4_g φ a W Φ m lam p 2 s t y k ∂μ)
        ≤ ENNReal.ofReal ν * (ENNReal.ofReal D0 * (∫⁻ s, M s ∂μ) ^ (1 / p) *
            (∫⁻ s, g s ∂μ) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hG2_int (by positivity)
      _ = ENNReal.ofReal D0 * (ENNReal.ofReal ν * (∫⁻ s, M s ∂μ) ^ (1 / p)) *
            (∫⁻ s, g s ∂μ) ^ (1 / q) := by ring
      _ ≤ ENNReal.ofReal D0 * ENNReal.ofReal X * (∫⁻ s, g s ∂μ) ^ (1 / q) := by
          have h := mul_le_mul_of_nonneg_left hPpow
            (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal D0)
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ ENNReal.ofReal D0 * ENNReal.ofReal X * ENNReal.ofReal (Q + 1) :=
          mul_le_mul_of_nonneg_left hIg_pow (by positivity)
      _ = ENNReal.ofReal (D0 * X * (Q + 1)) := hcomb_eq
      _ ≤ ENNReal.ofReal (Cfin * a⁻¹) := ENNReal.ofReal_le_ofReal hreal_final
  simpa [μ, a] using hFinal

end VPFPChaos.Tracking.A4

module

public import VPFPChaos.Tracking.H3P1Kernel

/-!
# P1 repaired H3 projection estimate

With the left exponential changed from `exp (lam s * Hk (k + j) (append z y))`
to `exp (lam s * Hk k z)` and the backward ODE `trkH4_lamODE lam T`, the
projection estimate follows from weighted Hölder in the projected variables.
The exterior kinetic factor produced by `Hk (k + j)` is exactly absorbed by
`exp (-(lam T * ∑ |v_y|²))` and the `L^{q'}(w^{⊗ j})` dual weight, so there is
no exterior moment loss: the constant is `1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Nonnegativity of the spatial weight `Wcal`. -/
lemma trkH3_p1_Wcal_nonneg (m : ℝ) (q k : ℕ) (z : Fin k → Phase) :
    0 ≤ trkH3_Wcal m q k z := by
  unfold trkH3_Wcal
  exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _

/-- Nonnegativity of `wtensor`. -/
lemma trkH3_p1_wtensor_nonneg (m lamStar : ℝ) (j : ℕ) (y : Fin j → Phase) :
    0 ≤ trkH3_wtensor m lamStar j y := by
  unfold trkH3_wtensor trkH3_w
  exact Finset.prod_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- The repaired projection predicate: the left exponential is `exp (lam s * Hk k z)`,
with the backward ODE hypothesis on `lam`. -/
noncomputable def trkH3_p1_projectionRepaired (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (_hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s C : ℝ)
    (j : ℕ) (hkj : k + j ≤ n)
    (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ) : Prop :=
  (∀ z y, 0 ≤ Φ z y) →
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
              trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
                (Fin.append z y) * Φ z y) ∂volume) ^ q
          * ENNReal.ofReal (trkH3_Wcal m q k z)) ^ (1 / (q : ℝ) : ℝ)
      ≤ ENNReal.ofReal (C * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
            fIn W Z lam t s)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  trkH3_wtensor m (lam T) j y) ∂volume)
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ))

/-- **ENNReal form of the repaired Hölder projection estimate.**  This is the
exact estimate proved by Hölder; it does not involve any real Bochner integral. -/
theorem trkH3_p1_projection_ennreal_bound
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (_hk : k ≤ n) {q : ℕ} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ}
    {t s : ℝ} {j : ℕ} (hkj : k + j ≤ n)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N) (hq4 : 4 ≤ q)
    (hlam : trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t) (hj : j = 1 ∨ j = 2)
    (hΦnn : ∀ z y, 0 ≤ Φ z y)
    (hΦmeas : Measurable (Function.uncurry Φ)) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
              trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
                (Fin.append z y) * Φ z y) ∂volume) ^ q
          * ENNReal.ofReal (trkH3_Wcal m q k z)) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
            ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
                trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
              trkH3_Wcal m q (k + j) w) ∂volume) ^ (1 / (q : ℝ) : ℝ)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  trkH3_wtensor m (lam T) j y) ∂volume)
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  classical
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hs.1.trans (hs.2.trans ht.2), le_rfl⟩
  let hd : (Fin (k + j) → Phase) → ℝ :=
    trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
  let Vext : (Fin (k + j) → Phase) → ℝ := fun w =>
    ∑ l : Fin j, ‖(w (Fin.natAdd k l)).2‖ ^ 2
  let Eneg : (Fin (k + j) → Phase) → ℝ :=
    fun w => Real.exp (-(lam T * Vext w))
  let F0 : (Fin (k + j) → Phase) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N (k + j) w) * hd w)
  let F : (Fin (k + j) → Phase) → ℝ≥0∞ := fun w =>
    F0 w * ENNReal.ofReal (Eneg w)
  let P : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞ :=
    fun z y => ENNReal.ofReal (Φ z y)
  have hHk_meas : Measurable (trkH3_Hk φ N (k + j)) :=
    trkH3_p1_Hk_measurable hφ (by omega : 1 ≤ N) (k + j)
  have hd_meas : Measurable hd :=
    trkH3_p1_hdens_measurable φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
  have hVext_cont : Continuous Vext := by
    refine continuous_finsetSum Finset.univ fun l _ => ?_
    have hcoord : Continuous (fun w : Fin (k + j) → Phase =>
        (w (Fin.natAdd k l)).2) :=
      (continuous_apply (Fin.natAdd k l)).snd
    exact (continuous_norm.comp hcoord).pow 2
  have hEneg_meas : Measurable Eneg := by
    exact Real.continuous_exp.measurable.comp
      (continuous_const.mul hVext_cont).neg.measurable
  have hF0_meas : Measurable F0 := by
    have hexp : Measurable (fun w : Fin (k + j) → Phase =>
        Real.exp (lam s * trkH3_Hk φ N (k + j) w)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
    exact ENNReal.measurable_ofReal.comp (hexp.mul hd_meas)
  have hF_meas : Measurable F :=
    hF0_meas.mul (ENNReal.measurable_ofReal.comp hEneg_meas)
  have hP_meas : Measurable (Function.uncurry P) := by
    have h := ENNReal.measurable_ofReal.comp hΦmeas
    convert h using 1
    ext p
    rfl
  -- Apply the existing weighted Hölder core.
  have hholder := VPFPChaos.Tracking.H3.trkH3_projection_holder_weighted
    (k := k) (j := j) (q := q) hq2 m (lam T) hF_meas hP_meas
  -- Compare the original inner integral with the Hölder one.
  have hinner_le : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin j → Phase,
          ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
            hd (Fin.append z y) * Φ z y) ∂volume)
        ≤ ∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y ∂volume := by
    intro z
    refine lintegral_mono_ae ?_
    have hcmp := trkH3_p1_exp_compare_ae hφ hN hj hlam hsT z
    filter_upwards [hcmp] with y hy
    have hhd_nn : 0 ≤ hd (Fin.append z y) := trkH3_p1_hdens_nonneg φ m N b M0 T E
      (k + j) hkj α u Gfun mfun fIn W Z t s (Fin.append z y)
    have hΦ_nn : 0 ≤ Φ z y := hΦnn z y
    have hexp_le : Real.exp (lam s * trkH3_Hk φ N k z) ≤
        Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) *
          Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) := hy
    have hreal_le : Real.exp (lam s * trkH3_Hk φ N k z) * hd (Fin.append z y) * Φ z y ≤
        (Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) * hd (Fin.append z y)) *
          (Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) * Φ z y) := by
      have h1 : Real.exp (lam s * trkH3_Hk φ N k z) * hd (Fin.append z y) ≤
          (Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) *
              Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
            hd (Fin.append z y) := by
        exact mul_le_mul_of_nonneg_right hexp_le hhd_nn
      calc Real.exp (lam s * trkH3_Hk φ N k z) * hd (Fin.append z y) * Φ z y
          = (Real.exp (lam s * trkH3_Hk φ N k z) * hd (Fin.append z y)) * Φ z y := rfl
        _ ≤ ((Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) *
                Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
              hd (Fin.append z y)) * Φ z y :=
            mul_le_mul_of_nonneg_right h1 hΦ_nn
        _ = (Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) * hd (Fin.append z y)) *
              (Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) * Φ z y) := by ring
    have hof := ENNReal.ofReal_le_ofReal hreal_le
    -- identify right side with `F (Fin.append z y) * P z y`
    have hright : F (Fin.append z y) * P z y =
        ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) *
              hd (Fin.append z y)) *
            (Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) * Φ z y)) := by
      have hhd2_nn : 0 ≤ hd (Fin.append z y) := trkH3_p1_hdens_nonneg φ m N b M0 T E
        (k + j) hkj α u Gfun mfun fIn W Z t s (Fin.append z y)
      simp only [F, F0, P, Eneg, Vext, Fin.append_right]
      have hA_nn : 0 ≤ Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) *
          hd (Fin.append z y) := mul_nonneg (Real.exp_pos _).le hhd2_nn
      have hB_nn : 0 ≤ Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) :=
        (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul hA_nn]
      rw [← ENNReal.ofReal_mul (mul_nonneg hA_nn hB_nn)]
      congr 1
      ring
    rw [hright]
    exact hof
  -- Bound the original outer integral by the Hölder outer integral.
  have hL_orig_le : (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
              hd (Fin.append z y) * Φ z y) ∂volume) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z)) ≤
      ∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y ∂volume) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z) := by
    refine lintegral_mono fun z => ?_
    have hpow := pow_le_pow_left₀ bot_le (hinner_le z) q
    exact mul_le_mul_of_nonneg_right hpow bot_le
  -- Absorb the exterior kinetic factor in the Hölder moment.
  let Wcal := trkH3_Wcal m q
  let extra := VPFPChaos.Tracking.H3.trkH3_extraKin (lam T) q j
  let Iext : ℝ≥0∞ := ∫⁻ w : Fin (k + j) → Phase,
    F w ^ q * ENNReal.ofReal (Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i)))
  let M : ℝ≥0∞ := ∫⁻ w : Fin (k + j) → Phase,
    F0 w ^ q * ENNReal.ofReal (Wcal (k + j) w)
  have hmoment : Iext ≤ M := by
    refine lintegral_mono fun w => ?_
    let V : ℝ := Vext w
    have hVnn : 0 ≤ V := by
      dsimp [V, Vext]
      exact Finset.sum_nonneg fun l _ => sq_nonneg _
    have hWnn : 0 ≤ Wcal (k + j) w := trkH3_p1_Wcal_nonneg m q (k + j) w
    have hTpos : 0 < lam T := hlam.1 T hTmem
    have hEnegq : Eneg w ^ q = Real.exp (-((q : ℝ) * (lam T * V))) := by
      dsimp [Eneg]
      rw [← Real.exp_natCast_mul q (-(lam T * V))]
      congr 1
      ring
    have hextra_eq : extra (fun i : Fin j => w (Fin.natAdd k i)) =
        Real.exp (lam T * ((q : ℝ) - 1) * V) := by
      dsimp [extra, V, Vext, VPFPChaos.Tracking.H3.trkH3_extraKin]
    have hexp_le : Eneg w ^ q * extra (fun i : Fin j => w (Fin.natAdd k i)) ≤ 1 := by
      rw [hEnegq, hextra_eq, ← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have hP : 0 ≤ lam T * V := mul_nonneg hTpos.le hVnn
      have heq : -((q : ℝ) * (lam T * V)) + lam T * ((q : ℝ) - 1) * V =
          -(lam T * V) := by ring
      rw [heq]
      exact neg_nonpos.mpr hP
    have hEpos : 0 < Eneg w := by
      dsimp [Eneg]
      exact Real.exp_pos _
    have hcombine : ENNReal.ofReal (Eneg w ^ q) *
        ENNReal.ofReal (Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i))) ≤
        ENNReal.ofReal (Wcal (k + j) w) := by
      have hE_nn : 0 ≤ Eneg w ^ q := pow_nonneg hEpos.le q
      have hWex_nn : 0 ≤ Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i)) := by
        refine mul_nonneg hWnn ?_
        dsimp [extra, VPFPChaos.Tracking.H3.trkH3_extraKin]
        exact (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul hE_nn]
      have hprod_le : Eneg w ^ q * (Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i))) ≤
          Wcal (k + j) w := by
        have hx := mul_le_mul_of_nonneg_left hexp_le hWnn
        -- rearrange
        calc Eneg w ^ q * (Wcal (k + j) w * extra (fun i => w (Fin.natAdd k i)))
            = (Eneg w ^ q * extra (fun i => w (Fin.natAdd k i))) * Wcal (k + j) w := by ring
          _ ≤ 1 * Wcal (k + j) w := by
              exact mul_le_mul_of_nonneg_right hexp_le hWnn
          _ = Wcal (k + j) w := one_mul _
      exact ENNReal.ofReal_le_ofReal hprod_le
    calc F w ^ q * ENNReal.ofReal (Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i)))
        = (F0 w * ENNReal.ofReal (Eneg w)) ^ q *
            ENNReal.ofReal (Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i))) := rfl
      _ = (F0 w ^ q * (ENNReal.ofReal (Eneg w)) ^ q) *
            ENNReal.ofReal (Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i))) := by
          rw [mul_pow]
      _ = F0 w ^ q * (ENNReal.ofReal (Eneg w ^ q) *
            ENNReal.ofReal (Wcal (k + j) w * extra (fun i : Fin j => w (Fin.natAdd k i)))) := by
          rw [← ENNReal.ofReal_pow hEpos.le q]
          ring
      _ ≤ F0 w ^ q * ENNReal.ofReal (Wcal (k + j) w) := by
          exact mul_le_mul_of_nonneg_left hcombine bot_le
  -- Identify the dual supremum after replacing `P = ofReal Φ`.
  have hS_eq : (⨆ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            P z y ^ ((q : ℝ) / ((q : ℝ) - 1)) *
              ENNReal.ofReal (trkH3_wtensor m (lam T) j y) ∂volume)
          ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) =
      (⨆ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
              trkH3_wtensor m (lam T) j y) ∂volume)
          ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
    congr 1 with z
    congr 1
    refine lintegral_congr fun y => ?_
    have hq4R : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hq'nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) := div_nonneg hqpos.le hq1.le
    have hΦ_nonneg : 0 ≤ Φ z y := hΦnn z y
    have hwt_nn : 0 ≤ trkH3_wtensor m (lam T) j y := trkH3_p1_wtensor_nonneg m (lam T) j y
    dsimp [P]
    rw [ENNReal.ofReal_rpow_of_nonneg hΦ_nonneg hq'nn]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hΦ_nonneg _)]
  -- Combine.
  have hroot_le : ((∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
              hd (Fin.append z y) * Φ z y) ∂volume) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z)) ^ (1 / (q : ℝ) : ℝ)) ≤
      (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y ∂volume) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z)) ^ (1 / (q : ℝ) : ℝ) :=
    ENNReal.rpow_le_rpow hL_orig_le (by positivity)
  have hholder' : (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y ∂volume) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z)) ^ (1 / (q : ℝ) : ℝ) ≤
      Iext ^ (1 / (q : ℝ) : ℝ) *
        (⨆ z : Fin k → Phase,
          (∫⁻ y : Fin j → Phase,
              ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                trkH3_wtensor m (lam T) j y) ∂volume)
            ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
    have h0 := hholder
    simp only [Iext, F, F0, Eneg, Vext, P, Wcal] at h0 ⊢
    -- rewrite S_H to S
    rw [← hS_eq]
    exact h0
  have hI_le : Iext ^ (1 / (q : ℝ) : ℝ) ≤ M ^ (1 / (q : ℝ) : ℝ) :=
    ENNReal.rpow_le_rpow hmoment (by positivity)
  have hmul_le : Iext ^ (1 / (q : ℝ) : ℝ) *
        (⨆ z : Fin k → Phase,
          (∫⁻ y : Fin j → Phase,
              ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                trkH3_wtensor m (lam T) j y) ∂volume)
            ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) ≤
      M ^ (1 / (q : ℝ) : ℝ) *
        (⨆ z : Fin k → Phase,
          (∫⁻ y : Fin j → Phase,
              ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                trkH3_wtensor m (lam T) j y) ∂volume)
            ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
    exact mul_le_mul_of_nonneg_right hI_le bot_le
  refine hroot_le.trans (hholder'.trans ?_)
  have hM_eq : M = ∫⁻ w : Fin (k + j) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
        trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + j) w) ∂volume := by
    refine lintegral_congr fun w => ?_
    dsimp [M, F0, hd]
    have ha_nn : 0 ≤ Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
        trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w :=
      mul_nonneg (Real.exp_pos _).le
        (trkH3_p1_hdens_nonneg φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w)
    rw [← ENNReal.ofReal_pow ha_nn q]
    rw [← ENNReal.ofReal_mul (pow_nonneg ha_nn q)]
  rw [hM_eq] at hmul_le
  exact hmul_le

end VPFPChaos.Tracking.H3

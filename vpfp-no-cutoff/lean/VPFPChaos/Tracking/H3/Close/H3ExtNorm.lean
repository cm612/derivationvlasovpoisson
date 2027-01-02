module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.A4.GaussianKernel
public import VPFPChaos.Tracking.P3ANormClause
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H3 closing: exterior flux norm residual from the finite weighted moments

This file discharges `trkH3Close_ExtNormInput` from the finite weighted moments
`trkH3Close_FiniteInput`.

The proof has three independent analytic ingredients:
* `trkH3Close_lam_inv_eq`: along a solution of `λ' = -64 λ²` on `[0,T]` with
  `λ 0 = lam0`, one has `(λ T)⁻¹ = lam0⁻¹ + 64 T`;
* `trkH3Close_gauss_lintegral_le`: the Gaussian velocity integral
  `∫⁻ exp (-(λ T * ‖v‖²)) ≤ ofReal ((π / (λ T)) ^ (3 / 2))`;
* `trkH3Close_dual_bound`: the `L^{q'}(w)` dual norm of `A (x - ·)` is at most
  `Can * a ^ (1 - 3 / q) * max 1 ((π * (lam0⁻¹ + 64 T)) ^ (3 / 2))`, uniformly
  in `x`, using the `A`-norm clause `trkP3_ANorm_clause_repaired`.
`trkH3Close_ExtNormInput` then follows from `trkH3_m6_extProfile_lintegral_bound`
and `trkH3_m6_fluxNorm_ext_bound`; finiteness at level `k + 1` comes from
`trkH3Close_FiniteInput`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.A4
/-! ## Horizon lower bound and Gaussian integral for `λ` -/

/-- Along a positive solution of `λ' = -64 λ²` on `[0,T]` with `λ 0 = lam0`,
the reciprocal solves `(λ⁻¹)' = 64`. -/
lemma trkH3Close_lam_inv_eq {lam : ℝ → ℝ} {T lam0 : ℝ} (hT : 0 < T)
    (hlam : trkH4_lamODE lam T) (hlam0eq : lam 0 = lam0) :
    (lam T)⁻¹ = lam0⁻¹ + 64 * T := by
  have hcont : ContinuousOn (fun s : ℝ => (lam s)⁻¹) (Icc (0 : ℝ) T) := by
    have hlamc : ContinuousOn lam (Icc (0 : ℝ) T) := fun s hs =>
      (hlam.2 s hs).continuousAt.continuousWithinAt
    exact hlamc.inv₀ fun s hs => (hlam.1 s hs).ne'
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s : ℝ => (lam s)⁻¹) 64 x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) T := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hpos : lam x ≠ 0 := (hlam.1 x hxI).ne'
    have h := (hlam.2 x hxI).inv hpos
    convert h using 1
    field_simp [hpos]
  obtain ⟨c, _hc, hcval⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => (lam s)⁻¹)
    (fun _ => (64 : ℝ)) hT hcont hderiv
  have hTne : T - 0 ≠ 0 := by linarith
  have hmul : 64 * (T - 0) = (lam T)⁻¹ - (lam 0)⁻¹ := (eq_div_iff hTne).mp hcval
  rw [hlam0eq] at hmul
  linarith

/-- The lower Lebesgue integral of the velocity Gaussian at rate `c > 0`. -/
lemma trkH3Close_gauss_lintegral_le {c : ℝ} (hc : 0 < c) :
    (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖ ^ 2)))) ≤
      ENNReal.ofReal ((Real.pi / c) ^ (3 / 2 : ℝ)) := by
  have hint : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖ ^ 2))) volume := by
    simpa [neg_mul] using trkA4_integrable_rexp_neg_mul_sq_norm (b := c) hc
  have hval : (∫ v : Pos, Real.exp (-(c * ‖v‖ ^ 2))) = (Real.pi / c) ^ (3 / 2 : ℝ) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) (b := c) hc
    have hdim : Module.finrank ℝ Pos = 3 := by
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
      exact finrank_euclideanSpace_fin
    rw [hdim] at h
    simpa [neg_mul] using h
  have hnn : (0 : Pos → ℝ) ≤ᵐ[volume] fun v : Pos => Real.exp (-(c * ‖v‖ ^ 2)) :=
    Filter.Eventually.of_forall fun v => (Real.exp_pos _).le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

/-- The `λ`-dependent Gaussian constant of the exterior flux dual estimate. -/
noncomputable def trkH3Close_extG (lam0 T : ℝ) : ℝ :=
  max 1 ((Real.pi * (lam0⁻¹ + 64 * T)) ^ (3 / 2 : ℝ))

/-- The constant `extG` is at least one. -/
lemma trkH3Close_extG_ge_one (lam0 T : ℝ) : 1 ≤ trkH3Close_extG lam0 T :=
  le_max_left _ _

/-! ## The dual norm bound for `A (x - ·)` -/

set_option maxHeartbeats 800000 in
/-- Pointwise `L^{q'}(w)` bound for `A (x - ·)` against the single-particle weight
`w`, uniform in the retained configuration `z`. -/
lemma trkH3Close_dual_bound
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} (hm : 3 < m)
    {N : ℕ} (hN : 2 ≤ N) {q : ℕ} (hq2 : 2 ≤ q)
    {lam0 T : ℝ} {lamT : ℝ} (hlamTpos : 0 < lamT)
    (hlamInv : lamT⁻¹ ≤ lam0⁻¹ + 64 * T)
    {Can : ℝ} (hCan : 0 ≤ Can)
    (hAn : trkH3_A_norm φ N q ≤
      ENNReal.ofReal (Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ))))
    {k : ℕ} (i : Fin k) :
    ∀ z : Fin k → Phase,
      (∫⁻ y : Fin 1 → Phase,
        ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ ((q : ℝ) / ((q : ℝ) - 1)) *
          trkH3_wtensor m lamT 1 y)
        ∂(volume : Measure (Fin 1 → Phase)))
        ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) ≤
      ENNReal.ofReal (Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ)) *
        trkH3Close_extG lam0 T) := by
  set s : ℝ := (q : ℝ) / ((q : ℝ) - 1) with hsdef
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hspos : 0 < s := by rw [hsdef]; exact div_pos hqpos hqden
  have hsne : s ≠ 0 := hspos.ne'
  have hsge1 : 1 ≤ s := by
    rw [hsdef, le_div_iff₀ hqden]
    linarith
  have ha_pos : 0 < trkH3_a N := trkH3_a_pos hN
  have ha_nn : 0 ≤ trkH3_a N := ha_pos.le
  have hAmeas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x) :=
    trkH3Close_A_measurable hφ ha_pos
  have hpow_meas : Measurable (fun t : ℝ => t ^ s) :=
    (Real.continuous_rpow_const hspos.le).measurable
  -- the single-particle weight in terms of the phase coordinates
  have hwt : ∀ y : Fin 1 → Phase, trkH3_wtensor m lamT 1 y =
      (1 + ‖(y 0).1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lamT * ‖(y 0).2‖ ^ 2)) := by
    intro y
    rw [trkSupport_trkH3_wtensor_eq_invW_exp m lamT 1 y]
    unfold trkH3_invW
    rw [Fin.prod_univ_one, Fin.sum_univ_one]
  have hG1 : 1 ≤ trkH3Close_extG lam0 T := trkH3Close_extG_ge_one lam0 T
  have hG0 : 0 ≤ trkH3Close_extG lam0 T := by linarith
  intro z
  let x : Pos := (z i).1
  let H : Phase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p.1)‖ ^ s *
      ((1 + ‖p.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lamT * ‖p.2‖ ^ 2))))
  have hHmeas : Measurable H := by
    have hsub : Continuous (fun p : Phase => x - p.1) :=
      continuous_const.sub continuous_fst
    have hnorm : Measurable (fun p : Phase => ‖trkH3_A φ (trkH3_a N) (x - p.1)‖) :=
      continuous_norm.measurable.comp (hAmeas.comp hsub.measurable)
    have hAterm : Measurable (fun p : Phase =>
        ‖trkH3_A φ (trkH3_a N) (x - p.1)‖ ^ s) := hpow_meas.comp hnorm
    have hposw : Measurable (fun p : Phase => (1 + ‖p.1‖ ^ 2) ^ (-(m / 2))) := by
      have hc : Continuous (fun p : Phase => 1 + ‖p.1‖ ^ 2) :=
        continuous_const.add ((continuous_norm.comp continuous_fst).pow 2)
      exact (hc.rpow_const (fun p => Or.inl (ne_of_gt (by positivity :
        (0 : ℝ) < 1 + ‖p.1‖ ^ 2)))).measurable
    have hexp : Measurable (fun p : Phase => Real.exp (-(lamT * ‖p.2‖ ^ 2))) :=
      Real.continuous_exp.measurable.comp
        ((continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)).neg.measurable)
    exact ENNReal.measurable_ofReal.comp ((hAterm.mul (hposw.mul hexp)))
  -- pass from `Fin 1 → Phase` to `Phase`
  have h1 : (∫⁻ y : Fin 1 → Phase,
      ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ s * trkH3_wtensor m lamT 1 y))
      = ∫⁻ p : Phase, H p := by
    have hmp := volume_preserving_funUnique (Fin 1) Phase
    have hcomp := hmp.lintegral_comp hHmeas
    rw [← hcomp]
    refine lintegral_congr fun y => ?_
    have hu : (MeasurableEquiv.funUnique (Fin 1) Phase) y = y 0 := by
      rw [MeasurableEquiv.funUnique_apply]
      exact congrArg y (Subsingleton.elim default (0 : Fin 1))
    rw [hu]
    show ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^ s * trkH3_wtensor m lamT 1 y) =
      ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - (y 0).1)‖ ^ s *
        ((1 + ‖(y 0).1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lamT * ‖(y 0).2‖ ^ 2))))
    rw [hwt y]
    rfl
  -- split `Phase = Pos × Pos` by Tonelli
  have h2 : (∫⁻ p : Phase, H p) =
      (∫⁻ p : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s *
        (1 + ‖p‖ ^ 2) ^ (-(m / 2)))) *
      (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(lamT * ‖v‖ ^ 2)))) := by
    rw [Measure.volume_eq_prod Pos Pos]
    have hf_meas : Measurable (fun p : Pos =>
        ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s * (1 + ‖p‖ ^ 2) ^ (-(m / 2)))) := by
      have hsub : Continuous (fun p : Pos => x - p) := continuous_const.sub continuous_id
      have hnorm : Measurable (fun p : Pos => ‖trkH3_A φ (trkH3_a N) (x - p)‖) :=
        continuous_norm.measurable.comp (hAmeas.comp hsub.measurable)
      have hAterm : Measurable (fun p : Pos => ‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s) :=
        hpow_meas.comp hnorm
      have hposw : Measurable (fun p : Pos => (1 + ‖p‖ ^ 2) ^ (-(m / 2))) := by
        have hc : Continuous (fun p : Pos => 1 + ‖p‖ ^ 2) :=
          continuous_const.add (continuous_norm.pow 2)
        exact (hc.rpow_const (fun p => Or.inl (ne_of_gt (by positivity :
          (0 : ℝ) < 1 + ‖p‖ ^ 2)))).measurable
      exact ENNReal.measurable_ofReal.comp (hAterm.mul hposw)
    have hg_meas : Measurable (fun v : Pos =>
        ENNReal.ofReal (Real.exp (-(lamT * ‖v‖ ^ 2)))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          ((continuous_const.mul (continuous_norm.pow 2)).neg.measurable))
    have hprod := lintegral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
      hf_meas.aemeasurable hg_meas.aemeasurable
    rw [← hprod]
    refine lintegral_congr fun p => ?_
    have hnn1 : 0 ≤ ‖trkH3_A φ (trkH3_a N) (x - p.1)‖ ^ s * (1 + ‖p.1‖ ^ 2) ^ (-(m / 2)) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _)
    show ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p.1)‖ ^ s *
        ((1 + ‖p.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lamT * ‖p.2‖ ^ 2)))) = _
    rw [← ENNReal.ofReal_mul hnn1]
    congr 1
    ring
  -- the position integral: drop the weight and translate
  have h3 : (∫⁻ p : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s *
        (1 + ‖p‖ ^ 2) ^ (-(m / 2)))) ≤ trkH3_A_norm φ N q ^ s := by
    have hle1 : ∀ p : Pos, (1 + ‖p‖ ^ 2) ^ (-(m / 2)) ≤ 1 := by
      intro p
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by have := sq_nonneg ‖p‖; linarith) (by linarith)
    have hstep1 : (∫⁻ p : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s *
          (1 + ‖p‖ ^ 2) ^ (-(m / 2)))) ≤
        ∫⁻ p : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s) := by
      refine lintegral_mono fun p => ?_
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hle1 p))
    have hstep2 : (∫⁻ p : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s)) =
        ∫⁻ u : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) u‖ ^ s) := by
      simpa using lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
        (fun u : Pos => ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) u‖ ^ s)) x
    have hstep3 : (∫⁻ u : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) u‖ ^ s)) =
        trkH3_A_norm φ N q ^ s := by
      unfold trkH3_A_norm
      rw [← hsdef]
      rw [← ENNReal.rpow_mul]
      rw [show (1 / s) * s = 1 by field_simp [hsne], ENNReal.rpow_one]
    exact hstep1.trans (le_of_eq (hstep2.trans hstep3))
  -- the velocity integral
  have h4 : (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(lamT * ‖v‖ ^ 2)))) ≤
      ENNReal.ofReal (trkH3Close_extG lam0 T) := by
    refine (trkH3Close_gauss_lintegral_le hlamTpos).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (le_max_right _ _)
    refine Real.rpow_le_rpow (div_nonneg Real.pi_pos.le hlamTpos.le) ?_ (by norm_num)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hlamInv Real.pi_pos.le
  -- the `A`-norm bound
  let Acoef : ℝ := Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ))
  have hAcoef_nn : 0 ≤ Acoef := mul_nonneg hCan (Real.rpow_nonneg ha_nn _)
  have h5 : trkH3_A_norm φ N q ^ s ≤ ENNReal.ofReal (Acoef ^ s) := by
    refine (ENNReal.rpow_le_rpow hAn hspos.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hAcoef_nn hspos.le]
  -- combine
  have h6 : (∫⁻ p : Phase, H p) ≤ ENNReal.ofReal (Acoef ^ s * trkH3Close_extG lam0 T) := by
    rw [h2]
    calc (∫⁻ p : Pos, ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) (x - p)‖ ^ s *
            (1 + ‖p‖ ^ 2) ^ (-(m / 2)))) *
          (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(lamT * ‖v‖ ^ 2))))
        ≤ trkH3_A_norm φ N q ^ s * ENNReal.ofReal (trkH3Close_extG lam0 T) :=
          mul_le_mul h3 h4 bot_le bot_le
      _ ≤ ENNReal.ofReal (Acoef ^ s) * ENNReal.ofReal (trkH3Close_extG lam0 T) :=
          mul_le_mul h5 le_rfl bot_le bot_le
      _ = ENNReal.ofReal (Acoef ^ s * trkH3Close_extG lam0 T) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hAcoef_nn s)).symm
  have hGs : trkH3Close_extG lam0 T ≤ (trkH3Close_extG lam0 T) ^ s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG1 hsge1
  have hfin_le : (∫⁻ p : Phase, H p) ≤
      ENNReal.ofReal (Acoef * trkH3Close_extG lam0 T) ^ s := by
    refine h6.trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hAcoef_nn hG0) hspos.le]
    apply ENNReal.ofReal_le_ofReal
    show Acoef ^ s * trkH3Close_extG lam0 T ≤ (Acoef * trkH3Close_extG lam0 T) ^ s
    rw [Real.mul_rpow hAcoef_nn hG0]
    exact mul_le_mul_of_nonneg_left hGs (Real.rpow_nonneg hAcoef_nn s)
  rw [h1]
  calc (∫⁻ p : Phase, H p) ^ (1 / s)
      ≤ (ENNReal.ofReal (Acoef * trkH3Close_extG lam0 T) ^ s) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hfin_le (by positivity)
    _ = ENNReal.ofReal (Acoef * trkH3Close_extG lam0 T) := by
        rw [← ENNReal.rpow_mul, show s * (1 / s) = 1 by field_simp [hsne], ENNReal.rpow_one]

/-! ## Measurability of the exterior profile -/

/-- The exterior flux profile `trkH3_m6_extProfile` is measurable in the retained
configuration. -/
lemma trkH3Close_extProfile_measurable
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk1 : k + 1 ≤ n)
    (α : ℝ) {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} (i : Fin k) :
    Measurable (fun z : Fin k → Phase =>
      trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z) := by
  unfold trkH3_m6_extProfile
  have hA : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x) :=
    trkH3Close_A_measurable hφ (trkH3_a_pos hN)
  have hd : Measurable (fun w : Fin (k + 1) → Phase =>
      trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w) :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  have hSF : SFinite (volume : Measure (Fin 1 → Phase)) := by
    have : SigmaFinite (volume : Measure (Fin 1 → Phase)) := by
      rw [volume_pi]
      exact Measure.pi.sigmaFinite _
    infer_instance
  have huncurry : StronglyMeasurable (Function.uncurry fun (z : Fin k → Phase)
      (y : Fin 1 → Phase) =>
      (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s (Fin.append z y)) •
        trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)) := by
    have h1 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s (Fin.append p.1 p.2)) :=
      hd.comp (trkH3_append_measurable k 1)
    have h2 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
        trkH3_A φ (trkH3_a N) ((p.1 i).1 - (p.2 0).1)) := by
      have hzi : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.1 i).1) :=
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
      have hy0 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.2 0).1) :=
        measurable_fst.comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)
      exact hA.comp (hzi.sub hy0)
    exact (h1.smul h2).stronglyMeasurable
  have hint : StronglyMeasurable (fun z : Fin k → Phase =>
      ∫ y : Fin 1 → Phase,
        (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s (Fin.append z y)) •
          trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1) ∂(volume : Measure (Fin 1 → Phase))) :=
    huncurry.integral_prod_right
  exact hint.measurable.const_smul (((n : ℝ) - (k : ℝ)) / (N : ℝ))

/-! ## Discharging `trkH3Close_ExtNormInput` -/

set_option maxHeartbeats 800000 in
/-- **Exterior norm residual from finite weighted moments**: `trkH3Close_ExtNormInput`
follows from `trkH3Close_FiniteInput`. -/
theorem trkH3Close_extNormInput_of_finite (hFin : trkH3Close_FiniteInput) :
    trkH3Close_ExtNormInput := by
  intro T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt
  obtain ⟨Can, hCanpos, hAnClause⟩ := trkP3_ANorm_clause_repaired φ hφ
  let Cext : ℝ := max 1 (Can * Can * trkH3Close_extG lam0 T)
  have hCextpos : 0 < Cext := lt_of_lt_of_le one_pos (le_max_left _ _)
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
  have hr_an : InRange L0an ν N := trkH3Close_inRange_mono (le_max_left _ _) hrange
  have hr_f : InRange L0f ν N := trkH3Close_inRange_mono (le_max_right _ _) hrange
  have hq2 : 2 ≤ q := by
    rw [hqeq]
    unfold trkH3_q trkH3_L
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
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
    trkH3Close_A_measurable hφ ha_pos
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
  have hlin := trkH3_m6_extProfile_lintegral_bound (φ := φ) hφ hN k hk hk1 hq2 lam hlam ht hs
    i hAmeas hYfin1 hCd_nn hdual
  have hlin_ne_top : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hlin
  have hmeas_ext : Measurable (fun z : Fin k → Phase =>
      trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z) :=
    trkH3Close_extProfile_measurable (φ := φ) (m := m) (N := N) (b := b) (M0 := M0) (T := T)
      (E := E) (n := n) (k := k) (hφ := hφ) (hN := hN) (hk1 := hk1) (α := α) (i := i)
      (u := u) (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s)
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
  have hflux := trkH3_m6_fluxNorm_ext_bound (φ := φ) hφ hN k hk hk1 i hq2 lam hlam ht hs
    hAmeas hYfin1 hCd_nn hdual hmeas_ext (Filter.Eventually.of_forall fun _ => rfl) hInt
  have hYnn : 0 ≤ trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
    trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
  have hcd_le : Cd ≤ Cext * trkH3_a N := by
    have hstep : Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤ Can * (Can * trkH3_a N) :=
      mul_le_mul_of_nonneg_left hAn.2 hCanpos.le
    have hG0 : 0 ≤ trkH3Close_extG lam0 T := by linarith [trkH3Close_extG_ge_one lam0 T]
    calc Cd = Can * (trkH3_a N) ^ (1 - 3 / (q : ℝ)) * trkH3Close_extG lam0 T := rfl
      _ ≤ Can * (Can * trkH3_a N) * trkH3Close_extG lam0 T :=
          mul_le_mul_of_nonneg_right hstep hG0
      _ = (Can * Can * trkH3Close_extG lam0 T) * trkH3_a N := by ring
      _ ≤ Cext * trkH3_a N := by
          refine mul_le_mul_of_nonneg_right ?_ ha_pos.le
          exact le_max_right _ _
  have hc_le1 : (((n : ℝ) - (k : ℝ)) / (N : ℝ)) ≤ 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_one hNpos]
    have : (n : ℝ) ≤ (N : ℝ) := hnhi
    linarith
  have hc_nn : 0 ≤ ((n : ℝ) - (k : ℝ)) / (N : ℝ) := by
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact div_nonneg (by linarith) hNpos.le
  have hflux_le : trkH3_fluxNorm φ m N q lam s k
      (fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z) ≤
      Cext * trkH3_a N *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
    refine hflux.trans ?_
    have h1 : (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd ≤ 1 * (Cext * trkH3_a N) :=
      mul_le_mul hc_le1 hcd_le hCd_nn zero_le_one
    calc (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
        ≤ (1 * (Cext * trkH3_a N)) *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
          mul_le_mul_of_nonneg_right h1 hYnn
      _ = Cext * trkH3_a N *
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by ring
  exact ⟨hInt, hflux_le⟩

end VPFPChaos.Tracking.H3Close

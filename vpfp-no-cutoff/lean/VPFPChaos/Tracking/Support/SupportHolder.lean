module

public import VPFPChaos.Tracking.Support.SupportHolderAux

/-!
# Support library for H2--H4: repaired Hölder projection with retained energy

This file proves the weighted Hölder projection estimate needed by the repaired H3
projection clause.  The left exponential is the retained energy
`exp (λ(s) 𝔥_k(z))` (not `exp (λ(s) 𝔥_{k+j}(z,y))`), so no exterior kinetic moment
is needed: when `g ≥ 0` on the relevant pairs,
`𝔥_{k+j}(z,y) ≥ 𝔥_k(z) + ∑_{ext}|v|²`, and the exterior exponential is absorbed by
the dual weight `w^{⊗j}` using `λ(T) ≤ λ(s)`.

Main declarations: `trkSupport_projection_holder_hk`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- **Repaired projected Hölder estimate.**  The left exponential uses only the retained
energy `𝔥_k(z)`; the lost exterior kinetic factor is absorbed by the dual weight
`w^{⊗j}` when `λ_T ≤ λ_S`, `λ_S ≥ 0` and `𝔥_{k+j}(z,y) ≥ 𝔥_k(z) + ∑ |v_y|²`. -/
theorem trkSupport_projection_holder_hk_ae
    {k j q : ℕ} (hq2 : 2 ≤ q) {m lamS lamT : ℝ}
    (φ : Pos → ℝ) (N : ℕ)
    (hlamS : 0 ≤ lamS) (hlam : lamT ≤ lamS)
    {h : (Fin (k + j) → Phase) → ℝ} (hh : ∀ w, 0 ≤ h w) (hhm : Measurable h)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y)
    (hΦm : Measurable (Function.uncurry Φ))
    (hHk_total_meas : Measurable fun w : Fin (k + j) → Phase =>
      Interface.trkH3_Hk φ N (k + j) w)
    (hHk_ae : ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod
        (volume : Measure (Fin j → Phase))),
      Interface.trkH3_Hk φ N k p.1 + (∑ l : Fin j, ‖(p.2 l).2‖ ^ 2) ≤
        Interface.trkH3_Hk φ N (k + j) (Fin.append p.1 p.2)) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
              h (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
          ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N (k + j) w) * h w) ^ q *
            ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w)
          ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  Interface.trkH3_wtensor m lamT j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  classical
  have hPhaseSF : SigmaFinite (volume : Measure Phase) := inferInstance
  have hkSF : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    rw [volume_pi]; infer_instance
  have hjSF : SigmaFinite (volume : Measure (Fin j → Phase)) := by
    rw [volume_pi]; infer_instance
  have hkjSF : SigmaFinite (volume : Measure (Fin (k + j) → Phase)) := by
    rw [volume_pi]; infer_instance
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : q ≠ 0 := by omega
  set q' : ℝ := (q : ℝ) / ((q : ℝ) - 1) with hq'def
  have hqden : ((q : ℝ) - 1) ≠ 0 := by linarith
  have hq'pos : 0 < q' := by
    rw [hq'def]
    exact div_pos hqpos (by linarith)
  have hq'ne : q' ≠ 0 := ne_of_gt hq'pos
  have hpq : ((q : ℝ)).HolderConjugate q' := by
    simpa [hq'def] using VPFPChaos.Tracking.H3.trkH3_holderConjugate_q hq2
  let rho : (Fin j → Phase) → ℝ := fun y => Interface.trkH3_Wcal m q j y
  have hrho_pos : ∀ y, 0 < rho y := by
    intro y
    unfold rho Interface.trkH3_Wcal
    refine Finset.prod_pos fun i _ => ?_
    exact Real.rpow_pos_of_pos (by positivity) _
  have hrho_cont : Continuous rho :=
    VPFPChaos.Tracking.H3.trkH3_Wcal_continuous m q j
  have hrho_pow_meas : ∀ r : ℝ, Measurable (fun y : Fin j → Phase => (rho y) ^ r) := by
    intro r
    exact (hrho_cont.rpow_const fun y => Or.inl (ne_of_gt (hrho_pos y))).measurable
  let F : (Fin (k + j) → Phase) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N (k + j) w) * h w)
  let P : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞ := fun z y =>
    ENNReal.ofReal (Real.exp (-(lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) * Φ z y)
  -- Pointwise domination of the repaired integrand by `F * P`.
  have hpt_one : ∀ (z : Fin k → Phase) (y : Fin j → Phase),
      Interface.trkH3_Hk φ N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
        Interface.trkH3_Hk φ N (k + j) (Fin.append z y) →
      ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
          h (Fin.append z y) * Φ z y) ≤ F (Fin.append z y) * P z y := by
    intro z y hzy
    have hexp : Real.exp (lamS * Interface.trkH3_Hk φ N k z) ≤
        Real.exp (lamS * Interface.trkH3_Hk φ N (k + j) (Fin.append z y)) *
          Real.exp (-(lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hstep := mul_le_mul_of_nonneg_left hzy hlamS
      have hsum : 0 ≤ lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2 := by
        refine mul_nonneg hlamS (Finset.sum_nonneg fun l _ => ?_)
        exact sq_nonneg _
      linarith
    have hh_append : 0 ≤ h (Fin.append z y) := hh _
    have hΦzy : 0 ≤ Φ z y := hΦ z y
    have hstep : Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
          h (Fin.append z y) * Φ z y ≤
        (Real.exp (lamS * Interface.trkH3_Hk φ N (k + j) (Fin.append z y)) *
            Real.exp (-(lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
          h (Fin.append z y) * Φ z y := by
      refine mul_le_mul_of_nonneg_right ?_ hΦzy
      refine mul_le_mul_of_nonneg_right hexp hh_append
    calc ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
            h (Fin.append z y) * Φ z y)
        ≤ ENNReal.ofReal ((Real.exp (lamS * Interface.trkH3_Hk φ N (k + j) (Fin.append z y)) *
              Real.exp (-(lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
            h (Fin.append z y) * Φ z y) := ENNReal.ofReal_le_ofReal hstep
      _ = F (Fin.append z y) * P z y := by
          unfold F P
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hh_append)]
          congr 1
          ring
  have hpt_sections : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      ∀ᵐ y ∂(volume : Measure (Fin j → Phase)),
        ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
          h (Fin.append z y) * Φ z y) ≤ F (Fin.append z y) * P z y := by
    filter_upwards [MeasureTheory.Measure.ae_ae_of_ae_prod hHk_ae] with z hz
    exact hz.mono fun y hy => hpt_one z y hy
  -- Weighted Hölder with the spatial weight `ρ = Wcal_j`.
  let f : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞ := fun z y =>
    F (Fin.append z y) * ENNReal.ofReal ((rho y) ^ (1 / (q : ℝ) : ℝ))
  let g : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞ := fun z y =>
    P z y * ENNReal.ofReal ((rho y) ^ (-(1 / (q : ℝ)) : ℝ))
  let B : (Fin k → Phase) → ℝ≥0∞ := fun z =>
    ∫⁻ y : Fin j → Phase,
      F (Fin.append z y) ^ q * ENNReal.ofReal (rho y)
      ∂(volume : Measure (Fin j → Phase))
  let D : (Fin k → Phase) → ℝ≥0∞ := fun z =>
    ∫⁻ y : Fin j → Phase,
      P z y ^ q' * ENNReal.ofReal ((rho y) ^ (-(1 / ((q : ℝ) - 1)) : ℝ))
      ∂(volume : Measure (Fin j → Phase))
  have hF_meas : Measurable F := by
    unfold F
    refine ENNReal.measurable_ofReal.comp ?_
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul hHk_total_meas)).mul hhm
  have hP_meas : Measurable (Function.uncurry P) := by
    unfold P
    refine ENNReal.measurable_ofReal.comp ?_
    have hsum_meas : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
        ∑ l : Fin j, ‖(p.2 l).2‖ ^ 2) := by
      refine Finset.measurable_sum _ fun l _ => ?_
      have hproj : Continuous (fun p : (Fin k → Phase) × (Fin j → Phase) =>
          (p.2 l).2) :=
        continuous_snd.comp ((continuous_apply l).comp continuous_snd)
      exact (hproj.norm.pow 2).measurable
    have harg : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
        -(lamS * ∑ l : Fin j, ‖(p.2 l).2‖ ^ 2)) := by
      exact (measurable_const.mul hsum_meas).neg
    have hexp_meas : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
        Real.exp (-(lamS * ∑ l : Fin j, ‖(p.2 l).2‖ ^ 2))) :=
      Real.continuous_exp.measurable.comp harg
    exact hexp_meas.mul hΦm
  have hFcomp : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
      F (Fin.append p.1 p.2)) := hF_meas.comp
        (VPFPChaos.Tracking.H3.trkH3_append_measurable k j)
  have hf_unc : Measurable (Function.uncurry f) := by
    refine hFcomp.mul ?_
    exact ENNReal.measurable_ofReal.comp ((hrho_pow_meas (1 / (q : ℝ))).comp measurable_snd)
  have hg_unc : Measurable (Function.uncurry g) := by
    refine hP_meas.mul ?_
    exact ENNReal.measurable_ofReal.comp ((hrho_pow_meas (-(1 / (q : ℝ)))).comp measurable_snd)
  have hfg : ∀ z y, f z y * g z y = F (Fin.append z y) * P z y := by
    intro z y
    have hcancel : (rho y) ^ (1 / (q : ℝ) : ℝ) *
        (rho y) ^ (-(1 / (q : ℝ)) : ℝ) = 1 := by
      rw [← Real.rpow_add (hrho_pos y), add_neg_cancel, Real.rpow_zero]
    calc f z y * g z y
        = (F (Fin.append z y) * ENNReal.ofReal ((rho y) ^ (1 / (q : ℝ) : ℝ))) *
            (P z y * ENNReal.ofReal ((rho y) ^ (-(1 / (q : ℝ)) : ℝ))) := rfl
      _ = (F (Fin.append z y) * P z y) *
            (ENNReal.ofReal ((rho y) ^ (1 / (q : ℝ) : ℝ)) *
              ENNReal.ofReal ((rho y) ^ (-(1 / (q : ℝ)) : ℝ))) := by
          ac_rfl
      _ = (F (Fin.append z y) * P z y) *
            ENNReal.ofReal ((rho y) ^ (1 / (q : ℝ) : ℝ) *
              (rho y) ^ (-(1 / (q : ℝ)) : ℝ)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hrho_pos y).le _)]
      _ = (F (Fin.append z y) * P z y) * 1 := by rw [hcancel, ENNReal.ofReal_one]
      _ = F (Fin.append z y) * P z y := mul_one _
  have hinner_le : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      (∫⁻ y : Fin j → Phase,
          ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
            h (Fin.append z y) * Φ z y)
          ∂(volume : Measure (Fin j → Phase))) ≤
        (B z) ^ (1 / (q : ℝ) : ℝ) * (D z) ^ (1 / q' : ℝ) := by
    filter_upwards [hpt_sections] with z hz
    have hle1 : (∫⁻ y : Fin j → Phase,
          ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
            h (Fin.append z y) * Φ z y)
          ∂(volume : Measure (Fin j → Phase))) ≤
        ∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase)) :=
      lintegral_mono_ae hz
    have hfz_meas : AEMeasurable (fun y : Fin j → Phase => f z y)
        (volume : Measure (Fin j → Phase)) := by
      exact (hf_unc.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hgz_meas : AEMeasurable (fun y : Fin j → Phase => g z y)
        (volume : Measure (Fin j → Phase)) := by
      exact (hg_unc.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume : Measure (Fin j → Phase)) hpq hfz_meas hgz_meas
    simp only [Pi.mul_apply] at hhold
    have hleft : (∫⁻ y : Fin j → Phase, (f z y) * (g z y)
        ∂(volume : Measure (Fin j → Phase))) =
        ∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase)) := by
      refine lintegral_congr fun y => ?_
      exact hfg z y
    have hfq : ∀ᵐ y ∂(volume : Measure (Fin j → Phase)),
        (f z y) ^ (q : ℝ) =
          F (Fin.append z y) ^ q * ENNReal.ofReal (rho y) := by
      refine Filter.Eventually.of_forall fun y => ?_
      have h1 : (f z y) ^ (q : ℝ) =
          F (Fin.append z y) ^ (q : ℝ) *
            (ENNReal.ofReal ((rho y) ^ (1 / (q : ℝ) : ℝ))) ^ (q : ℝ) := by
        simp only [f]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqpos.le]
      have h2 : F (Fin.append z y) ^ (q : ℝ) = F (Fin.append z y) ^ q :=
        ENNReal.rpow_natCast _ q
      have h3 : (ENNReal.ofReal ((rho y) ^ (1 / (q : ℝ) : ℝ))) ^ (q : ℝ) =
          ENNReal.ofReal (rho y) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hrho_pos y).le _) hqpos.le]
        congr 1
        rw [← Real.rpow_mul (hrho_pos y).le]
        have hqq : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp [hqpos.ne']
        rw [hqq, Real.rpow_one]
      rw [h1, h2, h3]
    have hgq : ∀ᵐ y ∂(volume : Measure (Fin j → Phase)),
        (g z y) ^ q' =
          P z y ^ q' * ENNReal.ofReal ((rho y) ^ (-(1 / ((q : ℝ) - 1)) : ℝ)) := by
      refine Filter.Eventually.of_forall fun y => ?_
      simp only [g]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq'pos.le]
      congr 1
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hrho_pos y).le _) hq'pos.le]
      congr 1
      rw [← Real.rpow_mul (hrho_pos y).le]
      congr 1
      rw [hq'def]
      field_simp [hqden, hqpos.ne']
    have hInt_f : (∫⁻ y : Fin j → Phase, (f z y) ^ (q : ℝ)
        ∂(volume : Measure (Fin j → Phase))) = B z := by
      simp only [B]
      exact lintegral_congr_ae hfq
    have hInt_g : (∫⁻ y : Fin j → Phase, (g z y) ^ q'
        ∂(volume : Measure (Fin j → Phase))) = D z := by
      simp only [D]
      exact lintegral_congr_ae hgq
    rw [hleft, hInt_f, hInt_g] at hhold
    exact hle1.trans (by simpa [one_div] using hhold)
  have hB_meas : Measurable B := by
    refine Measurable.lintegral_prod_right ?_
    exact ((hFcomp.pow_const q).mul
      (ENNReal.measurable_ofReal.comp (hrho_cont.measurable.comp measurable_snd)))
  -- The dual integral `D` is dominated by the `w^{⊗j}` dual integral.
  let S : ℝ≥0∞ := ⨆ z : Fin k → Phase,
    (∫⁻ y : Fin j → Phase,
        ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
          Interface.trkH3_wtensor m lamT j y)
        ∂(volume : Measure (Fin j → Phase)))
      ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)
  have hD_le_S : ∀ z : Fin k → Phase, (D z) ^ (1 / q' : ℝ) ≤ S := by
    intro z
    have hdual := trkSupport_dual_bound_trkH3 (j := j) (q := q) hq2
      (m := m) (lamS := lamS) (lamT := lamT) hlamS hlam
      (Ψ := fun y => Φ z y) (fun y => hΦ z y)
    have hDz : D z = (∫⁻ y : Fin j → Phase,
        (ENNReal.ofReal (Real.exp (-(lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) *
            Φ z y)) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
          ENNReal.ofReal ((Interface.trkH3_Wcal m q j y) ^
            (-(1 / ((q : ℝ) - 1)) : ℝ))
        ∂(volume : Measure (Fin j → Phase))) := by
      simp only [D, P, rho, q']
    rw [hDz]
    refine hdual.trans ?_
    exact le_iSup (fun z : Fin k → Phase =>
      (∫⁻ y : Fin j → Phase,
          ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
            Interface.trkH3_wtensor m lamT j y)
          ∂(volume : Measure (Fin j → Phase)))
        ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) z
  -- Outer `z` integration and identification of the `F`-term with the `(k+j)` moment.
  have hpoint : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      (∫⁻ y : Fin j → Phase,
          ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
            h (Fin.append z y) * Φ z y)
          ∂(volume : Measure (Fin j → Phase))) ^ q ≤ B z * S ^ q := by
    filter_upwards [hinner_le] with z hz
    let A := ∫⁻ y : Fin j → Phase,
      ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
        h (Fin.append z y) * Φ z y)
      ∂(volume : Measure (Fin j → Phase))
    have hstep : A ^ q ≤ ((B z) ^ (1 / (q : ℝ) : ℝ) * (D z) ^ (1 / q' : ℝ)) ^ q :=
      pow_le_pow_left₀ bot_le hz q
    have hBq : ((B z) ^ (1 / (q : ℝ) : ℝ)) ^ (q : ℝ) = B z := by
      rw [← ENNReal.rpow_mul]
      have hqq : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp [hqpos.ne']
      rw [hqq, ENNReal.rpow_one]
    have hDq : ((D z) ^ (1 / q' : ℝ)) ^ (q : ℝ) = (D z) ^ ((q : ℝ) / q') := by
      rw [← ENNReal.rpow_mul]
      congr 1
      ring
    have hDle : (D z) ^ ((q : ℝ) / q') ≤ S ^ q := by
      have hS := hD_le_S z
      calc (D z) ^ ((q : ℝ) / q')
          = ((D z) ^ (1 / q' : ℝ)) ^ (q : ℝ) := hDq.symm
        _ ≤ S ^ (q : ℝ) := by
            refine ENNReal.rpow_le_rpow hS hqpos.le
        _ = S ^ q := ENNReal.rpow_natCast S q
    have hfirst : ((B z) ^ (1 / (q : ℝ) : ℝ)) ^ q = B z := by
      rw [← ENNReal.rpow_natCast, hBq]
    calc A ^ q ≤ ((B z) ^ (1 / (q : ℝ) : ℝ) * (D z) ^ (1 / q' : ℝ)) ^ q := hstep
      _ = B z * (D z) ^ ((q : ℝ) / q') := by
          rw [mul_pow, hfirst, ← ENNReal.rpow_natCast (D z ^ (1 / q' : ℝ)) q, hDq]
      _ ≤ B z * S ^ q := mul_le_mul_of_nonneg_left hDle bot_le
  have hWcal_nn : ∀ z : Fin k → Phase, 0 ≤ Interface.trkH3_Wcal m q k z := by
    intro z
    unfold Interface.trkH3_Wcal
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  have houter_int : (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
              h (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ≤
      S ^ q * ∫⁻ z : Fin k → Phase,
        B z * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase)) := by
    have h1 : (∫⁻ z : Fin k → Phase,
          (∫⁻ y : Fin j → Phase,
              ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
                h (Fin.append z y) * Φ z y)
              ∂(volume : Measure (Fin j → Phase))) ^ q *
            ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase))) ≤
        ∫⁻ z : Fin k → Phase,
          (B z * S ^ q) * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hpoint] with z hz
      exact mul_le_mul_of_nonneg_right hz bot_le
    have h2 : (∫⁻ z : Fin k → Phase,
          (B z * S ^ q) * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase))) =
        S ^ q * ∫⁻ z : Fin k → Phase,
          B z * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase)) := by
      have hcomm : ∀ z : Fin k → Phase,
          (B z * S ^ q) * ENNReal.ofReal (Interface.trkH3_Wcal m q k z) =
            (B z * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)) * S ^ q := by
        intro z; ac_rfl
      simp_rw [hcomm]
      have hBm : Measurable (fun z : Fin k → Phase =>
          B z * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)) := by
        exact hB_meas.mul (ENNReal.measurable_ofReal.comp
          (VPFPChaos.Tracking.H3.trkH3_Wcal_continuous m q k).measurable)
      rw [lintegral_mul_const _ hBm, mul_comm]
    exact h1.trans_eq h2
  -- Identify `∫ B · Wcal_k` with the `(k+j)` moment.
  let H : (Fin (k + j) → Phase) → ℝ≥0∞ := fun w =>
    F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w)
  have hH_meas : Measurable H := by
    exact (hF_meas.pow_const q).mul (ENNReal.measurable_ofReal.comp
      (VPFPChaos.Tracking.H3.trkH3_Wcal_continuous m q (k + j)).measurable)
  have hI_eq : (∫⁻ z : Fin k → Phase,
        B z * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) =
      ∫⁻ w : Fin (k + j) → Phase, H w
        ∂(volume : Measure (Fin (k + j) → Phase)) := by
    rw [VPFPChaos.Tracking.H3.trkH3_lintegral_append k j H hH_meas]
    refine lintegral_congr fun z => ?_
    unfold B
    have hBintegrand_meas : Measurable (fun y : Fin j → Phase =>
        F (Fin.append z y) ^ q * ENNReal.ofReal (rho y)) := by
      have hpair : Measurable (fun y : Fin j → Phase => (z, y)) :=
        measurable_const.prodMk measurable_id
      have happ : Measurable (fun y : Fin j → Phase => Fin.append z y) :=
        (VPFPChaos.Tracking.H3.trkH3_append_measurable k j).comp hpair
      exact ((hF_meas.comp happ).pow_const q).mul
        (ENNReal.measurable_ofReal.comp (hrho_cont.measurable))
    rw [← lintegral_mul_const (ENNReal.ofReal (Interface.trkH3_Wcal m q k z)) hBintegrand_meas]
    refine lintegral_congr fun y => ?_
    have hWsplit := VPFPChaos.Tracking.H3.trkH3_Wcal_append m q k j z y
    simp only [H, rho]
    have hWk_nn := hWcal_nn z
    have hWj_pos : 0 < Interface.trkH3_Wcal m q j y := hrho_pos y
    calc F (Fin.append z y) ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q j y) *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        = F (Fin.append z y) ^ q *
            (ENNReal.ofReal (Interface.trkH3_Wcal m q j y) *
              ENNReal.ofReal (Interface.trkH3_Wcal m q k z)) := by ring
      _ = F (Fin.append z y) ^ q *
            ENNReal.ofReal (Interface.trkH3_Wcal m q j y *
              Interface.trkH3_Wcal m q k z) := by
          rw [← ENNReal.ofReal_mul hWj_pos.le]
      _ = F (Fin.append z y) ^ q *
            ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) (Fin.append z y)) := by
          rw [mul_comm (Interface.trkH3_Wcal m q j y), ← hWsplit]
  have hfinal_int : (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
              h (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ≤
      S ^ q * ∫⁻ w : Fin (k + j) → Phase, H w
        ∂(volume : Measure (Fin (k + j) → Phase)) := by
    refine houter_int.trans ?_
    rw [hI_eq]
  have hroot := ENNReal.rpow_le_rpow hfinal_int
    (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have hmulroot : (S ^ q * (∫⁻ w : Fin (k + j) → Phase, H w
        ∂(volume : Measure (Fin (k + j) → Phase)))) ^ (1 / (q : ℝ) : ℝ) =
      (S ^ q) ^ (1 / (q : ℝ) : ℝ) *
        (∫⁻ w : Fin (k + j) → Phase, H w
          ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))]
  have hSroot : (S ^ q) ^ (1 / (q : ℝ) : ℝ) = S := by
    rw [← ENNReal.rpow_natCast S q, ← ENNReal.rpow_mul,
      mul_one_div_cancel hqpos.ne', ENNReal.rpow_one]
  have hgoal := hroot.trans_eq hmulroot
  rw [hSroot] at hgoal
  refine hgoal.trans_eq ?_
  simp only [H]
  rw [mul_comm]

end VPFPChaos.Tracking.Support

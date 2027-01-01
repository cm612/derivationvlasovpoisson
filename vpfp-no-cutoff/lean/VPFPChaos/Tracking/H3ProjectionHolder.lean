module

public import VPFPChaos.Tracking.H3ProjectionCore
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Block H3: weighted Hölder projection estimate

This is the exact Hölder step behind the H3 projection clause.  For nonnegative
measurable `F` and `P`, projecting the last `j` phase variables costs the
`L^{q'}(w^{⊗ j})` norm of `P` and the weighted `L^q` moment of `F` with the
additional exterior kinetic factor `exp (λ (q - 1) ∑ |v_y|²)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `(x^{1/q})^q = x` for ENNReal (`q` as a natural power). -/
lemma trkH3_ennreal_rpow_inv_natCast (x : ℝ≥0∞) {q : ℕ} (hq : q ≠ 0) :
    (x ^ (1 / (q : ℝ) : ℝ)) ^ q = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [one_div, inv_mul_cancel₀ hq', ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
/-- **Weighted Hölder projection core.** -/
theorem trkH3_projection_holder_weighted
    {k j q : ℕ} (hq2 : 2 ≤ q) (m lamStar : ℝ)
    {F : (Fin (k + j) → Phase) → ℝ≥0∞}
    {P : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞}
    (hF : Measurable F) (hP : Measurable (Function.uncurry P)) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
          F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w *
            trkH3_extraKin lamStar q j (fun i : Fin j => w (Fin.natAdd k i)))
          ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                P z y ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  ENNReal.ofReal (Interface.trkH3_wtensor m lamStar j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  classical
  haveI hPhaseSF : SigmaFinite (volume : Measure Phase) := inferInstance
  haveI hkSF : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    rw [volume_pi]; infer_instance
  haveI hjSF : SigmaFinite (volume : Measure (Fin j → Phase)) := by
    rw [volume_pi]; infer_instance
  haveI hkjSF : SigmaFinite (volume : Measure (Fin (k + j) → Phase)) := by
    rw [volume_pi]; infer_instance
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set q' : ℝ := (q : ℝ) / ((q : ℝ) - 1) with hq'def
  have hqden : ((q : ℝ) - 1) ≠ 0 := by linarith
  have hq'pos : 0 < q' := by
    rw [hq'def]
    exact div_pos hqpos (by linarith)
  have hq'ne : q' ≠ 0 := ne_of_gt hq'pos
  have hpq : ((q : ℝ)).HolderConjugate q' := by
    simpa [hq'def] using trkH3_holderConjugate_q hq2
  let rho : (Fin j → Phase) → ℝ := Interface.trkH3_wtensor m lamStar j
  have hrho_pos : ∀ y, 0 < rho y := fun y => trkH3_wtensor_pos m lamStar j y
  have hrho_cont : Continuous rho := trkH3_wtensor_continuous m lamStar j
  have hrho_pow_meas : ∀ r : ℝ, Measurable (fun y : Fin j → Phase => (rho y) ^ r) := by
    intro r
    exact (hrho_cont.rpow_const fun y => Or.inl (ne_of_gt (hrho_pos y))).measurable
  let f : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞ := fun z y =>
    F (Fin.append z y) * ENNReal.ofReal ((rho y) ^ (-(1 / q') : ℝ))
  let g : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞ := fun z y =>
    P z y * ENNReal.ofReal ((rho y) ^ (1 / q' : ℝ))
  let B : (Fin k → Phase) → ℝ≥0∞ := fun z =>
    ∫⁻ y : Fin j → Phase,
      F (Fin.append z y) ^ q *
        ENNReal.ofReal ((rho y) ^ (-((q : ℝ) - 1) : ℝ))
      ∂(volume : Measure (Fin j → Phase))
  let D : (Fin k → Phase) → ℝ≥0∞ := fun z =>
    ∫⁻ y : Fin j → Phase,
      P z y ^ q' * ENNReal.ofReal (rho y)
      ∂(volume : Measure (Fin j → Phase))
  let S : ℝ≥0∞ := ⨆ z : Fin k → Phase, (D z) ^ (1 / q' : ℝ)
  have hFcomp : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
      F (Fin.append p.1 p.2)) := hF.comp (trkH3_append_measurable k j)
  have hf_unc : Measurable (Function.uncurry f) := by
    refine hFcomp.mul ?_
    exact ENNReal.measurable_ofReal.comp ((hrho_pow_meas (-(1 / q'))).comp measurable_snd)
  have hg_unc : Measurable (Function.uncurry g) := by
    refine hP.mul ?_
    exact ENNReal.measurable_ofReal.comp ((hrho_pow_meas (1 / q')).comp measurable_snd)
  have hFP_unc : Measurable (Function.uncurry fun z y =>
      F (Fin.append z y) * P z y) := hFcomp.mul hP
  have hfg : ∀ z y, f z y * g z y = F (Fin.append z y) * P z y := by
    intro z y
    have hcancel : (rho y) ^ (-(1 / q') : ℝ) * (rho y) ^ (1 / q' : ℝ) = 1 := by
      rw [← Real.rpow_add (hrho_pos y), neg_add_cancel, Real.rpow_zero]
    calc f z y * g z y
        = (F (Fin.append z y) * ENNReal.ofReal ((rho y) ^ (-(1 / q') : ℝ))) *
            (P z y * ENNReal.ofReal ((rho y) ^ (1 / q' : ℝ))) := rfl
      _ = (F (Fin.append z y) * P z y) *
            (ENNReal.ofReal ((rho y) ^ (-(1 / q') : ℝ)) *
              ENNReal.ofReal ((rho y) ^ (1 / q' : ℝ))) := by
          ac_rfl
      _ = (F (Fin.append z y) * P z y) *
            ENNReal.ofReal ((rho y) ^ (-(1 / q') : ℝ) * (rho y) ^ (1 / q' : ℝ)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hrho_pos y).le _)]
      _ = (F (Fin.append z y) * P z y) * 1 := by rw [hcancel, ENNReal.ofReal_one]
      _ = F (Fin.append z y) * P z y := mul_one _
  have hinner_le : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase))) ≤
        (B z) ^ (1 / (q : ℝ) : ℝ) * (D z) ^ (1 / q' : ℝ) := by
    intro z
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
          F (Fin.append z y) ^ q *
            ENNReal.ofReal ((rho y) ^ (-((q : ℝ) - 1) : ℝ)) := by
      refine Filter.Eventually.of_forall fun y => ?_
      have h1 : (f z y) ^ (q : ℝ) =
          F (Fin.append z y) ^ (q : ℝ) *
            (ENNReal.ofReal ((rho y) ^ (-(1 / q') : ℝ))) ^ (q : ℝ) := by
        simp only [f]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqpos.le]
      have h2 : F (Fin.append z y) ^ (q : ℝ) = F (Fin.append z y) ^ q :=
        ENNReal.rpow_natCast _ q
      have h3 : (ENNReal.ofReal ((rho y) ^ (-(1 / q') : ℝ))) ^ (q : ℝ) =
          ENNReal.ofReal ((rho y) ^ (-((q : ℝ) - 1) : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hrho_pos y).le _) hqpos.le]
        congr 1
        rw [← Real.rpow_mul (hrho_pos y).le]
        congr 1
        rw [hq'def]
        field_simp [hqden, hqpos.ne']
      rw [h1, h2, h3]
    have hgq : ∀ᵐ y ∂(volume : Measure (Fin j → Phase)),
        (g z y) ^ q' =
          P z y ^ q' * ENNReal.ofReal (rho y) := by
      refine Filter.Eventually.of_forall fun y => ?_
      simp only [g]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq'pos.le]
      congr 1
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hrho_pos y).le _) hq'pos.le]
      congr 1
      rw [← Real.rpow_mul (hrho_pos y).le]
      have hqq : (1 / q') * q' = 1 := by field_simp [hq'ne]
      rw [hqq, Real.rpow_one]
    have hInt_f : (∫⁻ y : Fin j → Phase, (f z y) ^ (q : ℝ)
        ∂(volume : Measure (Fin j → Phase))) = B z := by
      simp only [B]
      exact lintegral_congr_ae hfq
    have hInt_g : (∫⁻ y : Fin j → Phase, (g z y) ^ q'
        ∂(volume : Measure (Fin j → Phase))) = D z := by
      simp only [D]
      exact lintegral_congr_ae hgq
    rw [hleft, hInt_f, hInt_g] at hhold
    simpa [one_div] using hhold
  have hB_meas : Measurable B := by
    refine Measurable.lintegral_prod_right ?_
    have hpow : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
        (rho p.2) ^ (-((q : ℝ) - 1) : ℝ)) :=
      (hrho_pow_meas _).comp measurable_snd
    exact (hFcomp.pow_const q).mul (ENNReal.measurable_ofReal.comp hpow)
  have hD_meas : Measurable D := by
    refine Measurable.lintegral_prod_right ?_
    have hPpow : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
        P p.1 p.2 ^ q') :=
      ENNReal.continuous_rpow_const.measurable.comp hP
    have hrho : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) => rho p.2) :=
      hrho_cont.measurable.comp measurable_snd
    exact hPpow.mul (ENNReal.measurable_ofReal.comp hrho)
  have hpoint : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase))) ^ q ≤ B z * S ^ q := by
    intro z
    let A := ∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
      ∂(volume : Measure (Fin j → Phase))
    have hstep : A ^ q ≤ ((B z) ^ (1 / (q : ℝ) : ℝ) * (D z) ^ (1 / q' : ℝ)) ^ q := by
      exact pow_le_pow_left₀ bot_le (hinner_le z) q
    have hBq : ((B z) ^ (1 / (q : ℝ) : ℝ)) ^ (q : ℝ) = B z := by
      rw [← ENNReal.rpow_mul]
      have hqq : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp [hqpos.ne']
      rw [hqq, ENNReal.rpow_one]
    have hDq : ((D z) ^ (1 / q' : ℝ)) ^ (q : ℝ) = (D z) ^ ((q : ℝ) / q') := by
      rw [← ENNReal.rpow_mul]
      congr 1
      ring
    have hDle : (D z) ^ ((q : ℝ) / q') ≤ S ^ q := by
      calc (D z) ^ ((q : ℝ) / q')
          = ((D z) ^ (1 / q' : ℝ)) ^ (q : ℝ) := hDq.symm
        _ ≤ S ^ (q : ℝ) := by
            refine ENNReal.rpow_le_rpow ?_ hqpos.le
            exact le_iSup (fun z : Fin k → Phase => (D z) ^ (1 / q' : ℝ)) z
        _ = S ^ q := ENNReal.rpow_natCast S q
    -- convert nat power to real power for the first factor
    have hfirst : ((B z) ^ (1 / (q : ℝ) : ℝ)) ^ q = B z := by
      rw [← ENNReal.rpow_natCast, hBq]
    calc A ^ q ≤ ((B z) ^ (1 / (q : ℝ) : ℝ) * (D z) ^ (1 / q' : ℝ)) ^ q := hstep
      _ = B z * (D z) ^ ((q : ℝ) / q') := by
          rw [mul_pow, hfirst, ← ENNReal.rpow_natCast (D z ^ (1 / q' : ℝ)) q, hDq]
      _ ≤ B z * S ^ q := mul_le_mul_of_nonneg_left hDle bot_le
  have hWcal_nn : ∀ z : Fin k → Phase,
      0 ≤ Interface.trkH3_Wcal m q k z := by
    intro z
    unfold Interface.trkH3_Wcal
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  have houter_int : (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ≤
      S ^ q * ∫⁻ z : Fin k → Phase,
        B z * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase)) := by
    have h1 : (∫⁻ z : Fin k → Phase,
          (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
            ∂(volume : Measure (Fin j → Phase))) ^ q *
            ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase))) ≤
        ∫⁻ z : Fin k → Phase,
          (B z * S ^ q) * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
          ∂(volume : Measure (Fin k → Phase)) := by
      refine lintegral_mono fun z => ?_
      exact mul_le_mul_of_nonneg_right (hpoint z) bot_le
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
        exact hB_meas.mul (ENNReal.measurable_ofReal.comp (trkH3_Wcal_continuous m q k).measurable)
      rw [lintegral_mul_const _ hBm, mul_comm]
    exact h1.trans_eq h2
  -- identify the B integral with the weighted exterior moment
  let H : (Fin (k + j) → Phase) → ℝ≥0∞ := fun w =>
    F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w *
      trkH3_extraKin lamStar q j (fun i : Fin j => w (Fin.natAdd k i)))
  have hH_meas : Measurable H := by
    have hcontW : Continuous (Interface.trkH3_Wcal m q (k + j)) :=
      trkH3_Wcal_continuous m q (k + j)
    have hcontE : Continuous (fun w : Fin (k + j) → Phase =>
        trkH3_extraKin lamStar q j (fun i : Fin j => w (Fin.natAdd k i))) := by
      refine (trkH3_extraKin_continuous lamStar q j).comp ?_
      exact continuous_pi fun i => continuous_apply (Fin.natAdd k i)
    exact (hF.pow_const q).mul (ENNReal.measurable_ofReal.comp (hcontW.mul hcontE).measurable)
  have hI_eq : (∫⁻ z : Fin k → Phase,
        B z * ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) =
      ∫⁻ w : Fin (k + j) → Phase, H w
        ∂(volume : Measure (Fin (k + j) → Phase)) := by
    rw [trkH3_lintegral_append k j H hH_meas]
    refine lintegral_congr fun z => ?_
    unfold B
    have hBintegrand_meas : Measurable (fun y : Fin j → Phase =>
        F (Fin.append z y) ^ q *
          ENNReal.ofReal ((rho y) ^ (-((q : ℝ) - 1) : ℝ))) := by
      have hpair : Measurable (fun y : Fin j → Phase => (z, y)) :=
        measurable_const.prodMk measurable_id
      have happ : Measurable (fun y : Fin j → Phase => Fin.append z y) :=
        (trkH3_append_measurable k j).comp hpair
      have h1 : Measurable (fun y : Fin j → Phase => F (Fin.append z y)) :=
        hF.comp happ
      exact (h1.pow_const q).mul
        (ENNReal.measurable_ofReal.comp (hrho_pow_meas _))
    rw [← lintegral_mul_const (ENNReal.ofReal (Interface.trkH3_Wcal m q k z)) hBintegrand_meas]
    refine lintegral_congr fun y => ?_
    -- pointwise rewrite: product of Wcal_k and rho^{-(q-1)} = Wcal_{k+j} * extraKin
    have hrho_eq := trkH3_wtensor_rpow_neg_eq m lamStar q j y
    have hWsplit := trkH3_Wcal_append m q k j z y
    have happend : (fun i : Fin j => Fin.append z y (Fin.natAdd k i)) = y := by
      funext i
      exact Fin.append_right z y i
    simp only [H]
    rw [hrho_eq, happend]
    have hWk_nn : 0 ≤ Interface.trkH3_Wcal m q k z := hWcal_nn z
    have hWj_nn : 0 ≤ Interface.trkH3_Wcal m q j y := by
      unfold Interface.trkH3_Wcal
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    have hE_nn : 0 ≤ trkH3_extraKin lamStar q j y := by
      unfold trkH3_extraKin
      exact (Real.exp_pos _).le
    have hWjE_nn : 0 ≤ Interface.trkH3_Wcal m q j y * trkH3_extraKin lamStar q j y :=
      mul_nonneg hWj_nn hE_nn
    have hinner : ENNReal.ofReal (Interface.trkH3_Wcal m q j y * trkH3_extraKin lamStar q j y) *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z) =
        ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) (Fin.append z y) *
            trkH3_extraKin lamStar q j y) := by
      rw [← ENNReal.ofReal_mul hWjE_nn]
      congr 1
      calc (Interface.trkH3_Wcal m q j y * trkH3_extraKin lamStar q j y) *
            Interface.trkH3_Wcal m q k z
          = (Interface.trkH3_Wcal m q k z * Interface.trkH3_Wcal m q j y) *
              trkH3_extraKin lamStar q j y := by ring
        _ = Interface.trkH3_Wcal m q (k + j) (Fin.append z y) *
              trkH3_extraKin lamStar q j y := by rw [← hWsplit]
    rw [mul_assoc, hinner]

  have hfinal_int : (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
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
  rw [mul_comm]

end VPFPChaos.Tracking.H3

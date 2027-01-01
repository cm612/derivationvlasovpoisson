module

public import VPFPChaos.Tracking.H3ProjectionCore
public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Support library for H2--H4: auxiliary facts for the repaired Hölder projection

This file holds the weight identities and the pointwise-to-dual absorption step used by
`SupportHolder.lean`.  The main analytic point is that the exterior exponential from
the retained energy is absorbed by the `w^{⊗j}` dual weight with constant `1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `(x^{1/q})^q = x` for `ENNReal` when `q ≠ 0`. -/
lemma trkSupport_ennreal_rpow_inv_natCast (x : ℝ≥0∞) {q : ℕ} (hq : q ≠ 0) :
    (x ^ (1 / (q : ℝ) : ℝ)) ^ q = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [one_div, inv_mul_cancel₀ hq', ENNReal.rpow_one]

/-- The product weight `w^{⊗j}` is the spatial inverse weight times the exterior
kinetic exponential. -/
lemma trkSupport_trkH3_wtensor_eq_invW_exp (m lamStar : ℝ) (j : ℕ)
    (y : Fin j → Phase) :
    Interface.trkH3_wtensor m lamStar j y =
      VPFPChaos.Tracking.H3.trkH3_invW m j y *
        Real.exp (-(lamStar * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) := by
  unfold Interface.trkH3_wtensor Interface.trkH3_w
    VPFPChaos.Tracking.H3.trkH3_invW
  rw [show Real.exp (-(lamStar * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) =
      ∏ l : Fin j, Real.exp (-(lamStar * ‖(y l).2‖ ^ 2)) by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]]
  rw [← Finset.prod_mul_distrib]

/-- The H4 product weight `w^{⊗j}` is the spatial inverse weight times the exterior
kinetic exponential. -/
lemma trkSupport_trkH4_wtensor_eq_invW_exp (m lamStar : ℝ) (j : ℕ)
    (y : Fin j → Phase) :
    Interface.trkH4_wtensor m lamStar j y =
      VPFPChaos.Tracking.H3.trkH3_invW m j y *
        Real.exp (-(lamStar * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) := by
  rw [show Interface.trkH4_wtensor m lamStar j y =
      Interface.trkH3_wtensor m lamStar j y from rfl]
  exact trkSupport_trkH3_wtensor_eq_invW_exp m lamStar j y

set_option maxHeartbeats 800000 in
/-- Absorbption of the exterior Gaussian factor into the `w^{⊗j}` dual weight. -/
lemma trkSupport_dual_bound_trkH3 {j q : ℕ} (hq2 : 2 ≤ q) {m lamS lamT : ℝ}
    (hlamS : 0 ≤ lamS) (hlam : lamT ≤ lamS)
    {Ψ : (Fin j → Phase) → ℝ} (hΨ : ∀ y, 0 ≤ Ψ y) :
    (∫⁻ y : Fin j → Phase,
        (ENNReal.ofReal (Real.exp (-(lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) * Ψ y)) ^
            ((q : ℝ) / ((q : ℝ) - 1)) *
          ENNReal.ofReal ((Interface.trkH3_Wcal m q j y) ^
            (-(1 / ((q : ℝ) - 1)) : ℝ))
        ∂(volume : Measure (Fin j → Phase)))
      ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)
      ≤ (∫⁻ y : Fin j → Phase,
          ENNReal.ofReal ((Ψ y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
            Interface.trkH3_wtensor m lamT j y)
          ∂(volume : Measure (Fin j → Phase)))
        ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set q' : ℝ := (q : ℝ) / ((q : ℝ) - 1) with hq'def
  have hqden : ((q : ℝ) - 1) ≠ 0 := by linarith
  have hq'pos : 0 < q' := by
    rw [hq'def]
    exact div_pos hqpos (by linarith)
  have hq'ge1 : (1 : ℝ) ≤ q' := by
    rw [hq'def]
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ) - 1)]
    linarith
  let P : (Fin j → Phase) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (-(lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) * Ψ y)
  let D : ℝ≥0∞ := ∫⁻ y : Fin j → Phase,
    P y ^ q' * ENNReal.ofReal ((Interface.trkH3_Wcal m q j y) ^
      (-(1 / ((q : ℝ) - 1)) : ℝ))
    ∂(volume : Measure (Fin j → Phase))
  have hptD : ∀ y : Fin j → Phase,
      P y ^ q' * ENNReal.ofReal ((Interface.trkH3_Wcal m q j y) ^
          (-(1 / ((q : ℝ) - 1)) : ℝ)) ≤
        ENNReal.ofReal ((Ψ y) ^ q' * Interface.trkH3_wtensor m lamT j y) := by
    intro y
    have hPpow : P y ^ q' = ENNReal.ofReal
        (Real.exp (-(q' * (lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) * (Ψ y) ^ q') := by
      unfold P
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΨ y)) hq'pos.le]
      congr 1
      rw [Real.mul_rpow (Real.exp_pos _).le (hΨ y)]
      congr 1
      rw [← Real.exp_mul]
      congr 1
      ring
    have hrho_inv : (Interface.trkH3_Wcal m q j y) ^ (-(1 / ((q : ℝ) - 1)) : ℝ) =
        VPFPChaos.Tracking.H3.trkH3_invW m j y :=
      VPFPChaos.Tracking.H3.trkH3_Wcal_inv_eq m q j hq2 y
    have hPsiPow_nn : 0 ≤ (Ψ y) ^ q' := Real.rpow_nonneg (hΨ y) _
    have hinvW_nn : 0 ≤ VPFPChaos.Tracking.H3.trkH3_invW m j y := by
      unfold VPFPChaos.Tracking.H3.trkH3_invW
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
    have hsum_nn : 0 ≤ ∑ l : Fin j, ‖(y l).2‖ ^ 2 :=
      Finset.sum_nonneg fun l _ => sq_nonneg _
    have hexp_le : Real.exp (-(q' * (lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) ≤
        Real.exp (-(lamT * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hprod : lamT ≤ q' * lamS := by
        calc lamT ≤ lamS := hlam
          _ = 1 * lamS := (one_mul _).symm
          _ ≤ q' * lamS := mul_le_mul_of_nonneg_right hq'ge1 hlamS
      have hmul := mul_le_mul_of_nonneg_right hprod hsum_nn
      nlinarith
    have hcombine : (Ψ y) ^ q' *
        (Real.exp (-(q' * (lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
          VPFPChaos.Tracking.H3.trkH3_invW m j y) ≤
        (Ψ y) ^ q' * (VPFPChaos.Tracking.H3.trkH3_invW m j y *
          Real.exp (-(lamT * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) := by
      have hstep : (Ψ y) ^ q' *
            Real.exp (-(q' * (lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) ≤
          (Ψ y) ^ q' *
            Real.exp (-(lamT * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le hPsiPow_nn
      have hstep2 := mul_le_mul_of_nonneg_right hstep hinvW_nn
      calc (Ψ y) ^ q' *
            (Real.exp (-(q' * (lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
              VPFPChaos.Tracking.H3.trkH3_invW m j y)
          = ((Ψ y) ^ q' *
              Real.exp (-(q' * (lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2)))) *
              VPFPChaos.Tracking.H3.trkH3_invW m j y := by ring
        _ ≤ ((Ψ y) ^ q' *
              Real.exp (-(lamT * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
              VPFPChaos.Tracking.H3.trkH3_invW m j y := hstep2
        _ = (Ψ y) ^ q' * (VPFPChaos.Tracking.H3.trkH3_invW m j y *
              Real.exp (-(lamT * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) := by ring
    calc P y ^ q' * ENNReal.ofReal ((Interface.trkH3_Wcal m q j y) ^
          (-(1 / ((q : ℝ) - 1)) : ℝ))
        = ENNReal.ofReal ((Ψ y) ^ q' *
            (Real.exp (-(q' * (lamS * ∑ l : Fin j, ‖(y l).2‖ ^ 2))) *
              (Interface.trkH3_Wcal m q j y) ^ (-(1 / ((q : ℝ) - 1)) : ℝ))) := by
            rw [hPpow]
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hPsiPow_nn)]
            congr 1
            ring
      _ ≤ ENNReal.ofReal ((Ψ y) ^ q' * Interface.trkH3_wtensor m lamT j y) :=
            ENNReal.ofReal_le_ofReal (by
              rw [hrho_inv, trkSupport_trkH3_wtensor_eq_invW_exp]
              exact hcombine)
      _ = ENNReal.ofReal ((Ψ y) ^ q' * Interface.trkH3_wtensor m lamT j y) := rfl
  have hD_le : D ≤ ∫⁻ y : Fin j → Phase,
      ENNReal.ofReal ((Ψ y) ^ q' * Interface.trkH3_wtensor m lamT j y)
      ∂(volume : Measure (Fin j → Phase)) := by
    simp only [D]
    exact lintegral_mono fun y => hptD y
  have h := ENNReal.rpow_le_rpow hD_le (by positivity : (0 : ℝ) ≤ 1 / q')
  simpa only [D, q'] using h

end VPFPChaos.Tracking.Support

module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundBounds
public import RieszChaos.ProofsB.S11Migrate.M7.M7UniformSplit
public import RieszChaos.ProofsB.S5.Tested.KernelComparison
public import RieszChaos.ProofsB.S5.Tested.TestedVariationDefs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- The scalar coefficient whose integral bounds one force-derivative summand:
`r M^l(Y,W)` plus the transition term with indicator threshold `κ B_l(W)`. -/
noncomputable def m7StepCoeff (row : ScalesRow) (N : ℕ) (lval : ℝ) (κ : ℝ)
    (Y W : ℝ → Pos) (r : ℝ) : ℝ :=
  r * predictionM row N lval (Y r) (W r) +
    (if ‖Y r‖ ≤ κ * predictionRadius row N lval (W r) then (1 : ℝ) else 0) /
      (predictionRho row N lval (W r) *
        predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ)))

lemma predictionTheta_le_predictionRho
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) (W : Pos) :
    predictionTheta row N lval ≤ predictionRho row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hθle1 : predictionTheta row N lval ≤ 1 := by
    unfold predictionTheta
    have hratio : lval / signH row N ≤ 1 := (div_le_one hhpos).mpr hlh
    have hP : 0 < predictionP row := by
      unfold predictionP
      exact div_pos one_pos (sub_pos.mpr hd)
    have hden : 0 < 1 + predictionP row := by linarith
    have hexp : 0 ≤ 1 / (1 + predictionP row) := div_nonneg zero_le_one hden.le
    exact Real.rpow_le_one (div_nonneg hl.le hhpos.le) hratio hexp
  unfold predictionRho
  have hsq : predictionTheta row N lval ^ 2 ≤
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hW2 : 0 ≤ ‖W‖ ^ 2 := sq_nonneg _
    have hθ2le : predictionTheta row N lval ^ 2 ≤ 1 := by
      nlinarith [hθpos, hθle1, sq_nonneg (predictionTheta row N lval - 1)]
    nlinarith [hW2, hθ2le]
  calc predictionTheta row N lval
      = Real.sqrt (predictionTheta row N lval ^ 2) :=
        (Real.sqrt_sq hθpos.le).symm
    _ ≤ Real.sqrt ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2)) :=
        Real.sqrt_le_sqrt hsq

set_option maxHeartbeats 400000 in
lemma m7Coeff_intervalIntegrable
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {Y W : ℝ → Pos} (hY : ContinuousOn Y (Set.Icc 0 (signH row N)))
    (hW : ContinuousOn W (Set.Icc 0 (signH row N))) (κ : ℝ) :
    IntervalIntegrable (m7StepCoeff row N lval κ Y W) volume 0 (signH row N) := by
  classical
  let H : ℝ := signH row N
  have hHpos : 0 < H := signH_pos'' row hN
  have hHle1 : H ≤ 1 := signH_le_one'' row hrow hN
  let θ : ℝ := predictionTheta row N lval
  have hθpos : 0 < θ := predictionTheta_pos row hN hl
  have hBge : ∀ W' : Pos, lval ≤ predictionRadius row N lval W' :=
    fun W' => predictionRadius_ge_lval row hd hN hl hlh W'
  have hρge : ∀ W' : Pos, θ ≤ predictionRho row N lval W' :=
    fun W' => predictionTheta_le_predictionRho row hd hN hl hlh W'
  have hMle : ∀ (Y' W' : Pos), predictionM row N lval Y' W' ≤
      1 + lval ^ (-3 + (row.d : ℝ)) := by
    intro Y' W'
    unfold predictionM
    have hbase : lval ≤ predictionRadius row N lval W' + ‖Y'‖ := by
      have := hBge W'; have := norm_nonneg Y'; linarith
    have hbasepos : 0 < predictionRadius row N lval W' + ‖Y'‖ := by
      have := predictionRadius_pos row hN hl W'; have := norm_nonneg Y'; linarith
    have hexp : -3 + (row.d : ℝ) ≤ 0 := by linarith
    have := Real.rpow_le_rpow_of_nonpos hl hbase hexp
    linarith
  let C : ℝ := 1 * (1 + lval ^ (-3 + (row.d : ℝ))) +
      1 / (θ * lval ^ (2 - (row.d : ℝ)))
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ lval ^ (-3 + (row.d : ℝ)) := Real.rpow_nonneg hl.le _
    have h2 : 0 ≤ lval ^ (2 - (row.d : ℝ)) := Real.rpow_nonneg hl.le _
    have hdenpos : 0 < θ * lval ^ (2 - (row.d : ℝ)) := mul_pos hθpos
      (Real.rpow_pos_of_pos hl _)
    positivity
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) H,
      ‖m7StepCoeff row N lval κ Y W r‖ ≤ C := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := le_trans hr.2 hHle1
    have hMnn : 0 ≤ predictionM row N lval (Y r) (W r) :=
      predictionM_nonneg row hN hl (Y r) (W r)
    have hM := hMle (Y r) (W r)
    have hdenpos : 0 < predictionRho row N lval (W r) *
        predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ)) := by
      have hBp := predictionRadius_pos row hN hl (W r)
      have hρp := predictionRho_pos row N lval (W r) hθpos
      have hexp : 0 < 2 - (row.d : ℝ) := by linarith
      exact mul_pos hρp (Real.rpow_pos_of_pos hBp _)
    have hdenge : θ * lval ^ (2 - (row.d : ℝ)) ≤
        predictionRho row N lval (W r) *
          predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ)) := by
      have h1 : θ ≤ predictionRho row N lval (W r) := hρge (W r)
      have h2 : lval ^ (2 - (row.d : ℝ)) ≤
          predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ)) :=
        Real.rpow_le_rpow hl.le (hBge (W r)) (by linarith)
      have hρp : 0 ≤ predictionRho row N lval (W r) := (predictionRho_pos row N lval (W r) hθpos).le
      have hBpow : 0 ≤ lval ^ (2 - (row.d : ℝ)) := Real.rpow_nonneg hl.le _
      exact mul_le_mul h1 h2 hBpow hρp
    have hdenpos' : 0 < θ * lval ^ (2 - (row.d : ℝ)) := mul_pos hθpos
      (Real.rpow_pos_of_pos hl _)
    have hind : (if ‖Y r‖ ≤ κ * predictionRadius row N lval (W r) then (1 : ℝ) else 0) /
        (predictionRho row N lval (W r) *
          predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ))) ≤
        1 / (θ * lval ^ (2 - (row.d : ℝ))) := by
      have hnum0 : 0 ≤ (if ‖Y r‖ ≤ κ * predictionRadius row N lval (W r) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hnum1 : (if ‖Y r‖ ≤ κ * predictionRadius row N lval (W r) then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      calc (if ‖Y r‖ ≤ κ * predictionRadius row N lval (W r) then (1 : ℝ) else 0) /
            (predictionRho row N lval (W r) *
              predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ)))
          ≤ 1 / (predictionRho row N lval (W r) *
              predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ))) :=
            div_le_div_of_nonneg_right hnum1 hdenpos.le
        _ ≤ 1 / (θ * lval ^ (2 - (row.d : ℝ))) :=
            one_div_le_one_div_of_le hdenpos' hdenge
    have hfirst : r * predictionM row N lval (Y r) (W r) ≤
        1 * (1 + lval ^ (-3 + (row.d : ℝ))) := by
      have h1 : r * predictionM row N lval (Y r) (W r) ≤
          1 * (1 + lval ^ (-3 + (row.d : ℝ))) := by
        have h := mul_le_mul hr1 hM hMnn (by norm_num : (0 : ℝ) ≤ 1)
        simpa [one_mul] using h
      exact h1
    have hnonneg : 0 ≤ r * predictionM row N lval (Y r) (W r) +
        (if ‖Y r‖ ≤ κ * predictionRadius row N lval (W r) then (1 : ℝ) else 0) /
          (predictionRho row N lval (W r) *
            predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ))) := by
      refine add_nonneg (mul_nonneg hr0 hMnn) ?_
      exact div_nonneg (by split_ifs <;> norm_num) hdenpos.le
    unfold m7StepCoeff
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hsum := add_le_add hfirst hind
    simpa [C] using hsum
  -- measurability
  let s : Set ℝ := Set.Icc 0 H
  have hs : MeasurableSet s := measurableSet_Icc
  let Yext : ℝ → Pos := s.piecewise Y (fun _ => 0)
  let Wext : ℝ → Pos := s.piecewise W (fun _ => 0)
  have hYm : Measurable Yext :=
    ContinuousOn.measurable_piecewise hY continuousOn_const hs
  have hWm : Measurable Wext :=
    ContinuousOn.measurable_piecewise hW continuousOn_const hs
  let θrow : ℝ := predictionTheta row N lval
  have hθpos' : 0 < θrow := predictionTheta_pos row hN hl
  have hMcont : Continuous (fun p : Pos × Pos => predictionM row N lval p.1 p.2) :=
    continuous_predictionM row hN hl
  have hBcont : Continuous (fun W' : Pos => predictionRadius row N lval W') :=
    (contDiff_predictionRadius row N lval hθpos').continuous
  have hρcont : Continuous (fun W' : Pos => predictionRho row N lval W') :=
    (contDiff_predictionRho row N lval hθpos').continuous
  have hmeasc : Measurable (fun r : ℝ => m7StepCoeff row N lval κ Yext Wext r) := by
    unfold m7StepCoeff
    have hpair : Measurable (fun r : ℝ => (Yext r, Wext r)) := hYm.prodMk hWm
    have hMmeas : Measurable (fun r : ℝ => predictionM row N lval (Yext r) (Wext r)) := by
      refine Measurable.comp
        (g := fun p : Pos × Pos => predictionM row N lval p.1 p.2)
        (f := fun r : ℝ => (Yext r, Wext r)) ?_ hpair
      exact measurable_predictionM row N lval
    have hfirst : Measurable (fun r : ℝ =>
        r * predictionM row N lval (Yext r) (Wext r)) :=
      measurable_id.mul hMmeas
    have hBmeas : Measurable (fun r : ℝ => predictionRadius row N lval (Wext r)) := by
      refine Measurable.comp (g := fun W' : Pos => predictionRadius row N lval W')
        (f := Wext) ?_ hWm
      exact hBcont.measurable
    have hρmeas : Measurable (fun r : ℝ => predictionRho row N lval (Wext r)) := by
      refine Measurable.comp (g := fun W' : Pos => predictionRho row N lval W')
        (f := Wext) ?_ hWm
      exact hρcont.measurable
    have hYnorm : Measurable (fun r : ℝ => ‖Yext r‖) := by
      refine Measurable.comp (g := fun p : Pos => ‖p‖) (f := Yext) ?_ hYm
      exact measurable_norm
    have hcond : MeasurableSet {r : ℝ | ‖Yext r‖ ≤ κ * predictionRadius row N lval (Wext r)} :=
      measurableSet_le hYnorm (measurable_const.mul hBmeas)
    have hind : Measurable (fun r : ℝ =>
        (if ‖Yext r‖ ≤ κ * predictionRadius row N lval (Wext r) then (1 : ℝ) else 0) /
          (predictionRho row N lval (Wext r) *
            predictionRadius row N lval (Wext r) ^ (2 - (row.d : ℝ)))) := by
      have hnum : Measurable (fun r : ℝ =>
          if ‖Yext r‖ ≤ κ * predictionRadius row N lval (Wext r) then (1 : ℝ) else 0) := by
        classical
        exact Measurable.ite hcond measurable_const measurable_const
      have hpow : Measurable (fun r : ℝ =>
          predictionRadius row N lval (Wext r) ^ (2 - (row.d : ℝ))) :=
        hBmeas.pow_const _
      exact hnum.div (hρmeas.mul hpow)
    exact hfirst.add hind
  have heq : m7StepCoeff row N lval κ Y W =ᵐ[volume.restrict (Set.uIoc 0 H)]
      (fun r : ℝ => m7StepCoeff row N lval κ Yext Wext r) := by
    rw [Set.uIoc_of_le hHpos.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro r hr
    have hr' : r ∈ Set.Icc 0 H := ⟨hr.1.le, hr.2⟩
    simp [m7StepCoeff, Yext, Wext, s, hr']
  have hae : AEStronglyMeasurable (m7StepCoeff row N lval κ Y W)
      (volume.restrict (Set.uIoc 0 H)) :=
    (hmeasc.aestronglyMeasurable).congr heq.symm
  have hle : ∀ᵐ r ∂(volume.restrict (Set.uIoc 0 H)),
      ‖m7StepCoeff row N lval κ Y W r‖ ≤ C := by
    rw [Set.uIoc_of_le hHpos.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro r hr
    exact hbound r ⟨hr.1.le, hr.2⟩
  exact IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C)) hae hle

end RieszChaos.ProofsB.S11Migrate.M7

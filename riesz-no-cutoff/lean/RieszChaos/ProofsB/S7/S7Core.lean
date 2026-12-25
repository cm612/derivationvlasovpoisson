module

public import RieszChaos.ProofsB.S6.Integration
public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S4.S4Aux
public import RieszChaos.ProofsB.Sign.SignSwitchGeom
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# S7 core: one-particle volume/injectivity lemmas and predicted fibre data

This file contains the general injectivity/change-of-variables package for
the conditional volume estimates of `eq:twopred` (S7), together with the
explicit predicted-path definitions on the fibre of particle `j` and the
exact S5 input structure `S5FiberInput`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S7

open RieszChaos


theorem lintegral_le_of_injOn_det_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : MeasurableSet s)
    {F : E → E} {F' : E → E →L[ℝ] E}
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (F' x) s x)
    (hinj : Set.InjOn F s)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hdet : ∀ x ∈ s, m ≤ |(F' x).det|)
    {G : E → ℝ} (hG : ∀ x ∈ s, G x ≤ M)
    {B : Set E} (hsub : F '' s ⊆ B) :
    (∫⁻ x in s, ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal (M / m) * μ B := by
  have hM0 : 0 ≤ M / m := div_nonneg hM hm.le
  have hstep1 : (∫⁻ x in s, ENNReal.ofReal (G x) ∂μ) ≤
      ∫⁻ x in s, ENNReal.ofReal M ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ENNReal.ofReal_le_ofReal (hG x hx)
  have hstep2 : (∫⁻ x in s, ENNReal.ofReal M ∂μ) = ENNReal.ofReal M * μ s := by
    rw [setLIntegral_const]
  have hcv := lintegral_abs_det_fderiv_eq_addHaar_image (μ := μ) hs hF hinj
  have hmono2 : ENNReal.ofReal m * μ s ≤ μ (F '' s) := by
    rw [← hcv]
    calc ENNReal.ofReal m * μ s
        = ∫⁻ x in s, ENNReal.ofReal m ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal |(F' x).det| ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hs] with x hx
          exact ENNReal.ofReal_le_ofReal (hdet x hx)
  have hmono3 : ENNReal.ofReal m * μ s ≤ μ B := le_trans hmono2 (measure_mono hsub)
  have hm_ne0 : ENNReal.ofReal m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hm
  have hm_netop : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : μ s ≤ ENNReal.ofReal m⁻¹ * μ B := by
    have hinv : ENNReal.ofReal m⁻¹ = (ENNReal.ofReal m)⁻¹ := ENNReal.ofReal_inv_of_pos hm
    rw [hinv]
    calc μ s = (ENNReal.ofReal m)⁻¹ * (ENNReal.ofReal m * μ s) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne0 hm_netop, one_mul]
      _ ≤ (ENNReal.ofReal m)⁻¹ * μ B := by
          exact mul_le_mul_right hmono3 _
  calc (∫⁻ x in s, ENNReal.ofReal (G x) ∂μ)
      ≤ ∫⁻ x in s, ENNReal.ofReal M ∂μ := hstep1
    _ = ENNReal.ofReal M * μ s := hstep2
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal m⁻¹ * μ B) := by
        exact mul_le_mul_right hmul _
    _ = ENNReal.ofReal (M / m) * μ B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hM, div_eq_mul_inv]


/-! ## Ball volume and segment/injectivity lemmas -/

lemma volume_closedBall_le_ofReal (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Pos) (Metric.closedBall x r) ≤ ENNReal.ofReal (10 * r ^ 3) := by
  have hfin : (volume : Measure Pos) (Metric.closedBall x r) ≠ ⊤ :=
    (measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := x) (r := r)).ne
  rw [← ENNReal.ofReal_toReal hfin]
  have hreal : volume.real (Metric.closedBall x r) ≤ 10 * r ^ 3 :=
    closedBall_volume_real_le x hr
  rw [Measure.real] at hreal
  exact ENNReal.ofReal_le_ofReal hreal

noncomputable def fiberScaledDist (b h : ℝ) (z z' : Phase) : ℝ :=
  max (‖position z - position z'‖ / b) (‖velocity z - velocity z'‖ * (h / b))

lemma injOn_x_section_of_estimates
    {X : Phase → Pos} {S good : Set Phase} {b h : ℝ}
    (hb : 0 < b) (hh : 0 < h)
    (hgood_zone : ∀ z z' : Phase, z ∈ good → fiberScaledDist b h z z' ≤ 1 → z' ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun x' : Pos => X (x', velocity z)) (position z))
    (hderiv : ∀ z ∈ S, ‖fderiv ℝ (fun x' : Pos => X (x', velocity z)) (position z) -
        ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ))
    (hpre : ∀ z ∈ good, ∀ z' ∈ good, velocity z = velocity z' → X z = X z' →
        ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * b)
    (v : Pos) :
    Set.InjOn (fun x : Pos => X (x, v)) {x : Pos | (x, v) ∈ good} := by
  intro x hx x' hx' hXeq
  simp only [Set.mem_ofPred_eq] at hx hx'
  let z : Phase := (x, v)
  let z' : Phase := (x', v)
  have hz : z ∈ good := hx
  have hz' : z' ∈ good := hx'
  have hvel : velocity z = velocity z' := rfl
  have hX : X z = X z' := hXeq
  have hpre' : ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * b := hpre z hz z' hz' hvel hX
  have hsegS : ∀ w ∈ segment ℝ x x', (w, v) ∈ S := by
    intro w hw
    have hwdist : ‖x - w‖ ≤ ‖x - x'‖ := by
      rw [segment_eq_image] at hw
      rcases hw with ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hEq : x - ((1 - t) • x + t • x') = t • (x - x') := by
        simp only [sub_smul, one_smul, smul_sub]
        abel
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hsd : fiberScaledDist b h z (w, v) ≤ 1 := by
      unfold fiberScaledDist
      have h1 : ‖position z - position (w, v)‖ / b ≤ 1 := by
        change ‖x - w‖ / b ≤ 1
        rw [div_le_one hb]
        have hxw : ‖x - w‖ ≤ (1 / 2 : ℝ) * b := le_trans hwdist (le_trans hpre' (by linarith))
        linarith
      have h2 : ‖velocity z - velocity (w, v)‖ * (h / b) = 0 := by
        change ‖v - v‖ * (h / b) = 0
        simp
      rw [h2]
      exact max_le h1 (by norm_num)
    exact hgood_zone z (w, v) hz hsd
  have hderiv_seg : ∀ w ∈ segment ℝ x x',
      ‖fderiv ℝ (fun x' : Pos => X (x', v)) w - ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) := by
    intro w hw
    have hwS : (w, v) ∈ S := hsegS w hw
    have h := hderiv (w, v) hwS
    simpa only [position, velocity] using h
  have hdiff_seg : ∀ w ∈ segment ℝ x x',
      DifferentiableAt ℝ (fun x' : Pos => X (x', v)) w := by
    intro w hw
    have hwS : (w, v) ∈ S := hsegS w hw
    have h := hdiff (w, v) hwS
    simpa only [position, velocity] using h
  have hbound : ∀ w ∈ segment ℝ x x',
      ‖fderiv ℝ (fun x' : Pos => X (x', v)) w -
        ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) := hderiv_seg
  have hhas : ∀ w ∈ segment ℝ x x',
      HasFDerivWithinAt (fun w : Pos => X (w, v) - w)
        (fderiv ℝ (fun x' : Pos => X (x', v)) w - ContinuousLinearMap.id ℝ Pos)
        (segment ℝ x x') w := by
    intro w hw
    exact ((hdiff_seg w hw).hasFDerivAt.sub (hasFDerivAt_id w)).hasFDerivWithinAt
  have hmain := (convex_segment x x').norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w : Pos => X (w, v) - w)
    (f' := fun w : Pos => fderiv ℝ (fun x' : Pos => X (x', v)) w -
      ContinuousLinearMap.id ℝ Pos)
    (C := (1 / 20 : ℝ)) hhas hbound
    (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')
  have hX' : X (x, v) = X (x', v) := hXeq
  have hEq : (X (x', v) - x') - (X (x, v) - x) = -(x' - x) := by
    rw [← hX']
    abel
  rw [hEq, norm_neg] at hmain
  have hzero : ‖x' - x‖ = 0 := by nlinarith [norm_nonneg (x' - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

lemma injOn_v_section_of_estimates
    {X : Phase → Pos} {S good : Set Phase} {b h u : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hu : 0 < u)
    (hgood_zone : ∀ z z' : Phase, z ∈ good → fiberScaledDist b h z z' ≤ 1 → z' ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun v' : Pos => X (position z, v')) (velocity z))
    (hderiv : ∀ z ∈ S, ‖fderiv ℝ (fun v' : Pos => X (position z, v')) (velocity z) -
        u • ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) * u)
    (hpre : ∀ z ∈ good, ∀ z' ∈ good, position z = position z' → X z = X z' →
        ‖velocity z - velocity z'‖ ≤ (1 / 2 : ℝ) * (b / h))
    (x : Pos) :
    Set.InjOn (fun v : Pos => X (x, v)) {v : Pos | (x, v) ∈ good} := by
  intro v hv v' hv' hXeq
  simp only [Set.mem_ofPred_eq] at hv hv'
  let z : Phase := (x, v)
  let z' : Phase := (x, v')
  have hz : z ∈ good := hv
  have hz' : z' ∈ good := hv'
  have hpos : position z = position z' := rfl
  have hX : X z = X z' := hXeq
  have hpre' : ‖velocity z - velocity z'‖ ≤ (1 / 2 : ℝ) * (b / h) := hpre z hz z' hz' hpos hX
  have hbh : b / h * (h / b) = 1 := by field_simp [hb.ne', hh.ne']
  have hsegS : ∀ w ∈ segment ℝ v v', (x, w) ∈ S := by
    intro w hw
    have hwdist : ‖v - w‖ ≤ ‖v - v'‖ := by
      rw [segment_eq_image] at hw
      rcases hw with ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hEq : v - ((1 - t) • v + t • v') = t • (v - v') := by
        simp only [sub_smul, one_smul, smul_sub]
        abel
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hsd : fiberScaledDist b h z (x, w) ≤ 1 := by
      unfold fiberScaledDist
      have h1 : ‖position z - position (x, w)‖ / b = 0 := by
        change ‖x - x‖ / b = 0
        simp
      have h2 : ‖velocity z - velocity (x, w)‖ * (h / b) ≤ 1 := by
        change ‖v - w‖ * (h / b) ≤ 1
        have hvw : ‖v - w‖ ≤ (1 / 2 : ℝ) * (b / h) :=
          le_trans hwdist (le_trans hpre' (by linarith))
        calc ‖v - w‖ * (h / b) ≤ ((1 / 2 : ℝ) * (b / h)) * (h / b) := by
              exact mul_le_mul_of_nonneg_right hvw (div_nonneg hh.le hb.le)
          _ = 1 / 2 := by rw [mul_assoc, hbh, mul_one]
          _ ≤ 1 := by norm_num
      rw [h1]
      exact max_le (by norm_num) h2
    exact hgood_zone z (x, w) hz hsd
  have hderiv_seg : ∀ w ∈ segment ℝ v v',
      ‖fderiv ℝ (fun v' : Pos => X (x, v')) w - u • ContinuousLinearMap.id ℝ Pos‖ ≤
        (1 / 20 : ℝ) * u := by
    intro w hw
    have hwS : (x, w) ∈ S := hsegS w hw
    have h := hderiv (x, w) hwS
    simpa only [position, velocity] using h
  have hdiff_seg : ∀ w ∈ segment ℝ v v',
      DifferentiableAt ℝ (fun v' : Pos => X (x, v')) w := by
    intro w hw
    have hwS : (x, w) ∈ S := hsegS w hw
    have h := hdiff (x, w) hwS
    simpa only [position, velocity] using h
  have hhas : ∀ w ∈ segment ℝ v v',
      HasFDerivWithinAt (fun w : Pos => X (x, w) - u • w)
        (fderiv ℝ (fun v' : Pos => X (x, v')) w - u • ContinuousLinearMap.id ℝ Pos)
        (segment ℝ v v') w := by
    intro w hw
    have hlin : HasFDerivAt (fun w : Pos => u • w) (u • ContinuousLinearMap.id ℝ Pos) w := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) w).const_smul (R := ℝ) u
      have hfun : (u • (id : Pos → Pos)) = fun w : Pos => u • w := by
        funext w; rfl
      rw [hfun] at h
      exact h
    have hsub := (hdiff_seg w hw).hasFDerivAt.sub hlin
    have hsub' : HasFDerivWithinAt (fun w : Pos => X (x, w) - u • w)
        (fderiv ℝ (fun v' : Pos => X (x, v')) w - u • ContinuousLinearMap.id ℝ Pos)
        (segment ℝ v v') w := by
      have hfun : ((fun v' : Pos => X (x, v')) - (fun w : Pos => u • w)) =
          fun w : Pos => X (x, w) - u • w := by
        funext w; rfl
      rw [hfun] at hsub
      exact hsub.hasFDerivWithinAt
    exact hsub'
  have hmain := (convex_segment v v').norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w : Pos => X (x, w) - u • w)
    (f' := fun w : Pos => fderiv ℝ (fun v' : Pos => X (x, v')) w -
      u • ContinuousLinearMap.id ℝ Pos)
    (C := (1 / 20 : ℝ) * u) hhas hderiv_seg
    (left_mem_segment ℝ v v') (right_mem_segment ℝ v v')
  have hX' : X (x, v) = X (x, v') := hXeq
  have hEq : (X (x, v') - u • v') - (X (x, v) - u • v) = -(u • (v' - v)) := by
    rw [← hX']
    rw [smul_sub]
    abel
  rw [hEq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hu] at hmain
  have hzero : ‖v' - v‖ = 0 := by
    have h2 : (1 - (1 / 20 : ℝ)) * u * ‖v' - v‖ ≤ 0 := by nlinarith [hmain]
    have hcoef : 0 < (1 - (1 / 20 : ℝ)) * u := by positivity
    have hle0 : ‖v' - v‖ ≤ 0 := by
      by_contra hnot
      have hpos : 0 < ‖v' - v‖ := lt_of_not_ge hnot
      have hprod : 0 < (1 - (1 / 20 : ℝ)) * u * ‖v' - v‖ := mul_pos hcoef hpos
      linarith
    exact le_antisymm hle0 (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm



/-! ## Predicted position on the fibre of particle `j` -/

noncomputable def predictedPos (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ}
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) (u : ℝ) (Z : Config N) : Pos :=
  position (predictedPath α χ row flow.Φ n s N i j k u Z)

noncomputable def fiberX (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ}
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : Pos :=
  predictedPos α χ row flow n s N i j j u (Function.update Z j z)

noncomputable def fiberTarget (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ}
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) : Pos :=
  predictedPos α χ row flow n s N i j i u (Function.update Z j (0 : Phase))

def fiberGood (α : ℝ) (T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (Z : Config N) (z : Phase) : Prop :=
  PredictionGood 1 α T f χ flow s N (Function.update Z j z)

lemma predictedPos_left_omission {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) {Z Z' : Config N}
    (hZ : ∀ k, k ≠ j → Z k = Z' k) (u : ℝ) :
    predictedPos α χ row flow n s N i j i u Z =
      predictedPos α χ row flow n s N i j i u Z' := by
  unfold predictedPos
  rw [predictedPath_left_omission (α := α) (χ := χ) row hij hZ u]

lemma fiberTarget_eq {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) (u : ℝ) (Z : Config N) (z : Phase) :
    predictedPos α χ row flow n s N i j i u (Function.update Z j z) =
      fiberTarget α χ row flow n s N i j u Z := by
  unfold fiberTarget
  refine predictedPos_left_omission hij ?_ u
  intro k hk
  rw [Function.update_of_ne hk, Function.update_of_ne hk]

/-! ## S5 fibre input -/

/-- The exact S5 inputs required for the one-particle conditional bound.

* `S` is the small fixed neighbourhood of the good event in which the
  derivative estimates (ii) hold; `good_zone` says it contains every point
  within scaled distance `1` of a good configuration.  `measurable_good` and
  `continuous_X` are the measurability/continuity regularity inputs for the
  fibre.
* `preimage_close_x` and `preimage_close_v` are the `o(b')` and `o(b'/h)`
  two-preimage estimates following from (i) (with the `h/u` factor in the
  velocity coordinate); the constants `1/2` are a fixed small choice.
* `deriv_x_bound`, `deriv_v_bound` are `∂_{x_j}X_j = I + o(1)` and
  `∂_{v_j}X_j = u(I + o(1))` of (ii).
* `det_x_lower`, `det_v_lower` are the matching determinant bounds
  (`det ∂_{x_j}X_j = 1 + o(1)`, `det ∂_{v_j}X_j = u^3(1+o(1))`).
-/
structure S5FiberInput (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) where
  S : Set Phase
  measurable_good : MeasurableSet {z : Phase | fiberGood α T f χ row flow n s N i j Z z}
  continuous_X : ContinuousOn (fiberX α χ row flow n s N i j u Z) S
  good_zone : ∀ z z' : Phase, fiberGood α T f χ row flow n s N i j Z z →
    fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S
  diff_x : ∀ z ∈ S,
    DifferentiableAt ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z)
  deriv_x_bound : ∀ z ∈ S,
    ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
        (position z) - ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ)
  diff_v : ∀ z ∈ S,
    DifferentiableAt ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z)
  deriv_v_bound : ∀ z ∈ S,
    ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
        (velocity z) - u • ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) * u
  det_x_lower : ∀ z ∈ S,
    (1 / 2 : ℝ) ≤
      |(fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
        (position z)).det|
  det_v_lower : ∀ z ∈ S,
    u ^ 3 / 2 ≤
      |(fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
        (velocity z)).det|
  preimage_close_x : ∀ z z' : Phase,
    fiberGood α T f χ row flow n s N i j Z z →
    fiberGood α T f χ row flow n s N i j Z z' →
    velocity z = velocity z' → fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z' →
    ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * signBPrime row N
  preimage_close_v : ∀ z z' : Phase,
    fiberGood α T f χ row flow n s N i j Z z →
    fiberGood α T f χ row flow n s N i j Z z' →
    position z = position z' → fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z' →
    ‖velocity z - velocity z'‖ ≤ (1 / 2 : ℝ) * (signBPrime row N / signH row N)

lemma fiberScaledDist_self (b h : ℝ) (z : Phase) : fiberScaledDist b h z z = 0 := by
  unfold fiberScaledDist
  simp

lemma S5FiberInput.good_subset_S {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {u : ℝ} {Z : Config N}
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z) :
    {z : Phase | fiberGood α T f χ row flow n s N i j Z z} ⊆ hS5.S := by
  intro z hz
  exact hS5.good_zone z z hz (by rw [fiberScaledDist_self]; norm_num)

end RieszChaos.ProofsB.S7

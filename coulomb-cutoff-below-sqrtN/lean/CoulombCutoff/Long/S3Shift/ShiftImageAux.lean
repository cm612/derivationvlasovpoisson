module

public import CoulombCutoff.Long.S3Shift.Det
public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Long.S3Shift.InverseAux
public import CoulombCutoff.Long.S3Shift.RowsBAux
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Auxiliary lemmas for the passage from the good set to the image (rev3 §3.3, B.3.9)

Pieces of the proof of `shiftImage_of_good` and `H_diag_bound` (rev3 L1043-1051; node B.3.9):

* `referenceDensity_isProbability`: `μ_t = g_t dz` is a probability measure for the reference
  density;
* `AvgCtx.bPair_nonneg`, `jPair_nonneg`, `bPairEnl_nonneg`, `jPairEnl_nonneg`;
* `ite_rpow_integral_le_enl`, `AvgCtx.pair_le_three_enl`: if the relative paths of two pairs differ
  by at most `ε/4` on `[0, m]` then `B + J` of the first is at most `3 (B⁺ + J⁺)` (enlarged
  support `8m`) of the second ("the reference positions move by at most `ε/4`", L1008-1011);
* `AvgCtx.measurable_bPairEnl`, `measurable_jPairEnl`, `bPairEnl_le`, `jPairEnl_le`: measurability
  in the first point and a uniform bound, so that products of the enlarged kernels are integrable.

Main declarations: `referenceDensity_isProbability`, `AvgCtx.pair_le_three_enl`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `μ_t = g_t dz` is a probability measure for the reference density, `t ∈ [0, T]`, `N ≥ 2`. -/
theorem referenceDensity_isProbability {ω T β c κ : ℝ} {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    {ϕ : Phase → ℝ} {Cg : ℝ} (hD : LongData ω T β c κ W n fin ϕ Cg) {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hsol : LongSolution ω T β c fin f φ) {N : ℕ} (hN : 2 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) := by
  obtain ⟨C, Cσ, Csα, hR⟩ :=
    referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier hD.mollifierConstant
  obtain ⟨-, -, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hT := hD.time_pos
  obtain ⟨-, hpos, hint, -⟩ := hRt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint

/-- The integrand of `B_{ik}`, `J_{ik}` (any support radius `K`, exponent `p`) is nonnegative. -/
theorem ite_rpow_nonneg {ε K p : ℝ} (hε : 0 ≤ ε) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ (if r ≤ K then (ε + r) ^ (-p) else 0) := by
  split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

theorem AvgCtx.bPair_nonneg (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.bPair Cb ε N m t z z' := by
  unfold AvgCtx.bPair
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hm fun s _ => ite_rpow_nonneg hε _ (norm_nonneg _))

theorem AvgCtx.jPair_nonneg (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.jPair Cb ε N m t z z' := by
  unfold AvgCtx.jPair
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hm fun s _ => ite_rpow_nonneg hε _ (norm_nonneg _))

theorem AvgCtx.bPairEnl_nonneg (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.bPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.bPairEnl
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hm fun s _ => ite_rpow_nonneg hε _ (norm_nonneg _))

theorem AvgCtx.jPairEnl_nonneg (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.jPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.jPairEnl
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hm fun s _ => ite_rpow_nonneg hε _ (norm_nonneg _))

/-- Comparison of the truncated kernel integrals along two paths at distance `≤ ε/4`:
`∫₀^m 1_{|R'| ≤ 4m} (ε + |R'|)^{-p} ≤ (4/3)^p ∫₀^m 1_{|R| ≤ 8m} (ε + |R|)^{-p}`. -/
theorem ite_rpow_integral_le_enl {R R' : ℝ → Pos} (hR : Continuous R) (hR' : Continuous R')
    {ε m p : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (hεm : ε ≤ 16 * m) (hp : 0 ≤ p)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖R' s - R s‖ ≤ ε / 4) :
    ∫ s in (0 : ℝ)..m, (if ‖R' s‖ ≤ 4 * m then (ε + ‖R' s‖) ^ (-p) else 0) ≤
      (4 / 3) ^ p * ∫ s in (0 : ℝ)..m, (if ‖R s‖ ≤ 8 * m then (ε + ‖R s‖) ^ (-p) else 0) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hm
    (intervalIntegrable_ite_rpow hR' hε hp _ _)
    ((intervalIntegrable_ite_rpow hR hε hp _ _).const_mul _) fun s hs => ?_
  have hd' := hd s hs
  have h1 : ‖R s‖ ≤ ‖R' s‖ + ε / 4 := by
    have := norm_sub_norm_le (R s) (R' s)
    rw [norm_sub_rev] at this
    linarith
  have h2 : ‖R' s‖ ≤ ‖R s‖ + ε / 4 := by
    have := norm_sub_norm_le (R' s) (R s)
    linarith
  have hR0 := norm_nonneg (R s)
  have hR0' := norm_nonneg (R' s)
  by_cases h : ‖R' s‖ ≤ 4 * m
  · have h8 : ‖R s‖ ≤ 8 * m := by linarith
    simp only [h, h8, ite_true]
    have hlow : 3 / 4 * (ε + ‖R s‖) ≤ ε + ‖R' s‖ := by linarith
    have hpos : 0 < ε + ‖R s‖ := by positivity
    calc (ε + ‖R' s‖) ^ (-p) ≤ (3 / 4 * (ε + ‖R s‖)) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = (3 / 4) ^ (-p) * (ε + ‖R s‖) ^ (-p) := Real.mul_rpow (by norm_num) hpos.le
      _ = (4 / 3) ^ p * (ε + ‖R s‖) ^ (-p) := by
          congr 1
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
          norm_num
  · simp only [h, ite_false]
    refine mul_nonneg (by positivity) (ite_rpow_nonneg hε.le _ hR0)

theorem four_thirds_rpow_two : (4 / 3 : ℝ) ^ (2 : ℝ) ≤ 3 := by
  rw [Real.rpow_two]; norm_num

theorem four_thirds_rpow_three : (4 / 3 : ℝ) ^ (3 : ℝ) ≤ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

/-- **Comparison of `B + J` with the enlarged `B⁺ + J⁺`** (rev3 L1043-1047; B.3.9): if the relative
paths `s ↦ R_{-s}` of the pairs `(z, y)` and `(z', y')` differ by at most `ε/4` for `s ∈ [0, m]`
(`ε ≤ 16 m`), then `B_{zy} + J_{zy} ≤ 3 (B⁺_{z'y'} + J⁺_{z'y'})`. -/
theorem AvgCtx.pair_le_three_enl (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ)
    {m : ℝ} (hm : 0 < m) (hεm : ε ≤ 16 * m) (t : ℝ) (z y z' y' : Phase)
    (h1 : Continuous fun s : ℝ => c.relPos t (-s) z y)
    (h2 : Continuous fun s : ℝ => c.relPos t (-s) z' y')
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖c.relPos t (-s) z y - c.relPos t (-s) z' y'‖ ≤ ε / 4) :
    c.bPair Cb ε N m t z y + c.jPair Cb ε N m t z y ≤
      3 * (c.bPairEnl Cb ε N m t z' y' + c.jPairEnl Cb ε N m t z' y') := by
  have hB := ite_rpow_integral_le_enl h2 h1 hε hm.le hεm (by norm_num : (0 : ℝ) ≤ 2) hd
  have hJ := ite_rpow_integral_le_enl h2 h1 hε hm.le hεm (by norm_num : (0 : ℝ) ≤ 3) hd
  have hB0 : 0 ≤ ∫ s in (0 : ℝ)..m,
      (if ‖c.relPos t (-s) z' y'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z' y'‖) ^ (-(2 : ℝ))
        else 0) :=
    intervalIntegral.integral_nonneg hm.le fun s _ => ite_rpow_nonneg hε.le _ (norm_nonneg _)
  have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..m,
      (if ‖c.relPos t (-s) z' y'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z' y'‖) ^ (-(3 : ℝ))
        else 0) :=
    intervalIntegral.integral_nonneg hm.le fun s _ => ite_rpow_nonneg hε.le _ (norm_nonneg _)
  have e1 : c.bPair Cb ε N m t z y ≤ 3 * c.bPairEnl Cb ε N m t z' y' := by
    unfold AvgCtx.bPair AvgCtx.bPairEnl
    have h3 := mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_right
      four_thirds_rpow_two hB0)) (by positivity : (0 : ℝ) ≤ Cb / N)
    linarith
  have e2 : c.jPair Cb ε N m t z y ≤ 3 * c.jPairEnl Cb ε N m t z' y' := by
    unfold AvgCtx.jPair AvgCtx.jPairEnl
    have h3 := mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_right
      four_thirds_rpow_three hJ0)) (by positivity : (0 : ℝ) ≤ Cb * m / N)
    linarith
  linarith

/-- Joint continuity of the relative path `(s, z) ↦ R_{-s}(z, y)` in the first point. -/
theorem AvgCtx.relPos_neg_continuous_joint (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) (y : Phase) :
    Continuous fun p : ℝ × Phase => c.relPos t (-p.1) p.2 y := by
  have hc : ∀ w : Phase, Continuous fun p : ℝ × Phase => c.pathAt t (-p.1) w := fun w => by
    unfold AvgCtx.pathAt
    exact hφ.comp (by fun_prop : Continuous fun p : ℝ × Phase => (t + -p.1, t, w))
  unfold AvgCtx.relPos
  have h1 : Continuous fun p : ℝ × Phase => c.pathAt t (-p.1) p.2 := by
    unfold AvgCtx.pathAt
    exact hφ.comp (by fun_prop : Continuous fun p : ℝ × Phase => (t + -p.1, t, p.2))
  exact (continuous_fst.comp h1).sub (continuous_fst.comp (hc y))

/-- The truncated kernel integral is a measurable function of the first point, for a jointly
continuous relative path. -/
theorem measurable_ite_rpow_integral {R : ℝ → Phase → Pos}
    (hR : Continuous fun p : ℝ × Phase => R p.1 p.2) (ε K p m : ℝ) (hm : 0 ≤ m) :
    Measurable fun z : Phase =>
      ∫ s in (0 : ℝ)..m, (if ‖R s z‖ ≤ K then (ε + ‖R s z‖) ^ (-p) else 0) := by
  simp_rw [intervalIntegral.integral_of_le hm]
  have hm' : Measurable fun q : Phase × ℝ =>
      (if ‖R q.2 q.1‖ ≤ K then (ε + ‖R q.2 q.1‖) ^ (-p) else 0) := by
    have hRc : Continuous fun q : Phase × ℝ => R q.2 q.1 :=
      hR.comp (by fun_prop : Continuous fun q : Phase × ℝ => (q.2, q.1))
    exact Measurable.ite (measurableSet_le hRc.measurable.norm measurable_const)
      ((measurable_const.add hRc.measurable.norm).pow_const _) measurable_const
  exact (hm'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 m))).measurable

/-- `bPairEnl` is a measurable function of the first point (jointly continuous paths). -/
theorem AvgCtx.measurable_bPairEnl (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (Cb ε : ℝ) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (y : Phase) : Measurable fun z => c.bPairEnl Cb ε N m t z y := by
  unfold AvgCtx.bPairEnl
  exact (measurable_ite_rpow_integral (R := fun s z => c.relPos t (-s) z y)
    (c.relPos_neg_continuous_joint hφ t y) ε (8 * m) 2 m hm).const_mul _

/-- `jPairEnl` is a measurable function of the first point (jointly continuous paths). -/
theorem AvgCtx.measurable_jPairEnl (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (Cb ε : ℝ) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (y : Phase) : Measurable fun z => c.jPairEnl Cb ε N m t z y := by
  unfold AvgCtx.jPairEnl
  exact (measurable_ite_rpow_integral (R := fun s z => c.relPos t (-s) z y)
    (c.relPos_neg_continuous_joint hφ t y) ε (8 * m) 3 m hm).const_mul _

/-- Uniform bound `∫₀^m 1_{|R| ≤ K} (ε + |R|)^{-p} ≤ m ε^{-p}`. -/
theorem integral_ite_rpow_le {R : ℝ → Pos} (hR : Continuous R) {ε K p m : ℝ} (hε : 0 < ε)
    (hp : 0 ≤ p) (hm : 0 ≤ m) :
    ∫ s in (0 : ℝ)..m, (if ‖R s‖ ≤ K then (ε + ‖R s‖) ^ (-p) else 0) ≤ m * ε ^ (-p) := by
  have := intervalIntegral.integral_mono_on hm (intervalIntegrable_ite_rpow hR hε hp (K := K) 0 m)
    (intervalIntegrable_const (c := ε ^ (-p))) (fun s _ => by
      split_ifs
      · exact Real.rpow_le_rpow_of_nonpos hε (by linarith [norm_nonneg (R s)]) (by linarith)
      · exact Real.rpow_nonneg hε.le _)
  simpa [mul_comm] using this

/-- `0 ≤ B⁺_{zy} ≤ C m ε^{-2}/N` and `0 ≤ J⁺_{zy} ≤ C m² ε^{-3}/N` (continuous relative path). -/
theorem AvgCtx.bPairEnl_le (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (z y : Phase) (hc : Continuous fun s : ℝ => c.relPos t (-s) z y) :
    c.bPairEnl Cb ε N m t z y ≤ Cb / N * (m * ε ^ (-(2 : ℝ))) := by
  unfold AvgCtx.bPairEnl
  exact mul_le_mul_of_nonneg_left (integral_ite_rpow_le hc hε (by norm_num) hm) (by positivity)

theorem AvgCtx.jPairEnl_le (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (z y : Phase) (hc : Continuous fun s : ℝ => c.relPos t (-s) z y) :
    c.jPairEnl Cb ε N m t z y ≤ Cb * m / N * (m * ε ^ (-(3 : ℝ))) := by
  unfold AvgCtx.jPairEnl
  exact mul_le_mul_of_nonneg_left (integral_ite_rpow_le hc hε (by norm_num) hm) (by positivity)

/-- Joint continuity of the characteristics of a long-paper solution. -/
theorem longSolution_phi_continuous {ω T β c : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hsol : LongSolution ω T β c fin f φ) :
    Continuous fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2 :=
  IsVlasovCharacteristic.continuous (by simpa using hω) hsol.solution hsol.characteristic

/-- Weakening the exponent of `ShiftGood`: `c₀ ↦ c₀/2` (`L ≥ 1`, `p ≥ 0`). -/
theorem ShiftGood.half {c : AvgCtx} {β κ Cb σ Cσ c₀ C₁ C₂ t : ℝ} {N : ℕ} {Z : Config N}
    (hN : 1 ≤ N) (hc₀ : 0 < c₀) (h : ShiftGood c β κ Cb σ Cσ c₀ C₁ C₂ t Z) :
    ShiftGood c β κ Cb σ Cσ (c₀ / 2) C₁ C₂ t Z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hL : 1 ≤ lScale N := lScale_one_le hN
  have hexp : lScale N ^ (-c₀) ≤ lScale N ^ (-(c₀ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hp : 0 ≤ pLong β κ N := by
    unfold pLong
    exact Real.rpow_nonneg (by linarith) _
  exact ⟨h1, h2, h3, h4, fun i => (h5 i).trans hexp,
    h6.trans (mul_le_mul_of_nonneg_right hexp hp), h7⟩

/-- `bPair` is a measurable function of the first point (jointly continuous paths). -/
theorem AvgCtx.measurable_bPair (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (Cb ε : ℝ) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (y : Phase) : Measurable fun z => c.bPair Cb ε N m t z y := by
  unfold AvgCtx.bPair
  exact (measurable_ite_rpow_integral (R := fun s z => c.relPos t (-s) z y)
    (c.relPos_neg_continuous_joint hφ t y) ε (4 * m) 2 m hm).const_mul _

/-- `jPair` is a measurable function of the first point (jointly continuous paths). -/
theorem AvgCtx.measurable_jPair (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (Cb ε : ℝ) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (t : ℝ) (y : Phase) : Measurable fun z => c.jPair Cb ε N m t z y := by
  unfold AvgCtx.jPair
  exact (measurable_ite_rpow_integral (R := fun s z => c.relPos t (-s) z y)
    (c.relPos_neg_continuous_joint hφ t y) ε (4 * m) 3 m hm).const_mul _

theorem AvgCtx.norm_relPos_swap (c : AvgCtx) (t s : ℝ) (z z' : Phase) :
    ‖c.relPos t s z z'‖ = ‖c.relPos t s z' z‖ := by
  unfold AvgCtx.relPos
  exact norm_sub_rev _ _

/-- `B_{ik}` is symmetric in the two points. -/
theorem AvgCtx.bPair_symm (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    c.bPair Cb ε N m t z z' = c.bPair Cb ε N m t z' z := by
  unfold AvgCtx.bPair
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [c.norm_relPos_swap t (-s) z z']

/-- `J_{ik}` is symmetric in the two points. -/
theorem AvgCtx.jPair_symm (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    c.jPair Cb ε N m t z z' = c.jPair Cb ε N m t z' z := by
  unfold AvgCtx.jPair
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [c.norm_relPos_swap t (-s) z z']

/-- `∫ b(w, z)² dμ(w) ≤ ‖b‖²_{row,2}` for a nonnegative symmetric kernel measurable in the first
variable (in `ℝ≥0∞`, via `ofReal`). -/
theorem ofReal_integral_sq_le_rowNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b : α → α → ℝ} (hb0 : ∀ z z', 0 ≤ b z z') (hs : ∀ z z', b z z' = b z' z)
    (hm : ∀ z, Measurable fun w => b w z) (z : α) :
    ENNReal.ofReal (∫ w, b w z ^ 2 ∂μ) ≤ rowNorm μ b ^ 2 := by
  by_cases hi : Integrable (fun w => b w z ^ 2) μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun w => by positivity)]
    have hmeas : AEStronglyMeasurable (fun w => b z w) μ := by
      have : (fun w => b z w) = fun w => b w z := funext fun w => hs z w
      rw [this]; exact (hm z).aestronglyMeasurable
    have h1 : eLpNorm (fun w => b z w) 2 μ ^ 2 = ∫⁻ w, ENNReal.ofReal (b w z ^ 2) ∂μ := by
      have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hmeas
      have e1 : ((2 : NNReal) : ℝ≥0∞) = 2 := by norm_num
      have e2 : ((2 : NNReal) : ℝ) = 2 := by norm_num
      rw [e1, e2] at this
      rw [← ENNReal.rpow_two]
      refine this.trans ?_
      refine lintegral_congr fun w => ?_
      rw [ENNReal.rpow_two, hs z w, Real.eNorm_of_nonneg (hb0 _ _), ENNReal.ofReal_pow (hb0 _ _)]
    have h2 : eLpNorm (fun w => b z w) 2 μ ≤ rowNorm μ b := le_iSup (fun z => eLpNorm (fun z' => b z z') 2 μ) z
    rw [← h1]
    exact pow_le_pow_left h2 2
  · rw [integral_undef hi]; simp

open scoped InnerProductSpace in
/-- `|tr A| ≤ 3 ‖A‖` for an operator on `ℝ³`. -/
theorem abs_trace_le_three_mul_norm (A : Pos →L[ℝ] Pos) :
    |LinearMap.trace ℝ Pos A.toLinearMap| ≤ 3 * ‖A‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |⟪b i, A.toLinearMap (b i)⟫_ℝ| ≤ ∑ _i : Fin 3, ‖A‖ :=
        Finset.sum_le_sum fun i _ => by
        refine (abs_real_inner_le_norm _ _).trans ?_
        simp only [ContinuousLinearMap.coe_coe, b]
        have : ‖b i‖ = 1 := b.orthonormal.1 i
        calc _ ≤ ‖b i‖ * (‖A‖ * ‖b i‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
          _ = ‖A‖ := by rw [this]; ring
    _ = 3 * ‖A‖ := by simp

end CoulombCutoff

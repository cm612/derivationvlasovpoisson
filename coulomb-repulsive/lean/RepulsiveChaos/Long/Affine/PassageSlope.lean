module
public import RepulsiveChaos.Long.Affine.Chain

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB4 helper) The slope vector of a direction `v` for the slope `ξ`: `⟪(0, P v), ξ⟫ • v`. -/
noncomputable def slopeVec {d : ℕ} (P : CoordinateProj d) (ξ : Space (d+1)) (v : Pos) : Pos :=
  (inner ℝ (spaceTimeVector 0 (projection P v)) ξ) • v

theorem stv_proj_cont {d : ℕ} (P : CoordinateProj d) :
    Continuous (fun v : Pos => spaceTimeVector 0 (projection P v)) :=
  spaceTimeVector_continuous.comp (continuous_const.prodMk (projection_continuous P))

theorem slopeVec_cont {d : ℕ} (P : CoordinateProj d) (ξ : Space (d+1)) :
    Continuous (slopeVec P ξ) := by
  unfold slopeVec
  exact ((stv_proj_cont P).inner (𝕜 := ℝ) continuous_const).smul continuous_id

/-- (PB4 helper) For a unit direction and a slope of norm at most one, the slope vector has norm at most one. -/
theorem slopeVec_norm_le {d : ℕ} (P : CoordinateProj d) {ξ : Space (d+1)} (hξ : ‖ξ‖ ≤ 1) {v : Pos}
    (hv : ‖v‖ = 1) : ‖slopeVec P ξ v‖ ≤ 1 := by
  unfold slopeVec
  rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
  have h1 := abs_real_inner_le_norm (spaceTimeVector 0 (projection P v)) ξ
  have h2 := (StressChord.projection_norms P v 0).2.1
  rw [hv] at h2
  calc _ ≤ ‖spaceTimeVector 0 (projection P v)‖ * ‖ξ‖ := h1
    _ ≤ 1 * 1 := mul_le_mul h2 hξ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- (PB4 helper) One step of the slope chain: changing the slope from `ξ'` to `ξ` at the unit direction `v`
and moving the direction to the unit `w` costs at most `crossNorm v w` plus the slope switch. -/
theorem slopeVec_step {d : ℕ} (P : CoordinateProj d) {ξ ξ' : Space (d+1)} (hξ : ‖ξ‖ ≤ 1)
    {v w : Pos} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (V0 : Pos) :
    ‖slopeVec P ξ w - V0‖ ≤ crossNorm v w +
      |inner ℝ (spaceTimeVector 0 (projection P v)) (ξ - ξ')| + ‖slopeVec P ξ' v - V0‖ := by
  have h1 : ‖slopeVec P ξ w - slopeVec P ξ v‖ ≤ crossNorm v w :=
    vec_slope_change P ξ hξ v w hv hw
  have hdiff : slopeVec P ξ v - slopeVec P ξ' v =
      (inner ℝ (spaceTimeVector 0 (projection P v)) (ξ - ξ')) • v := by
    unfold slopeVec
    rw [← sub_smul, inner_sub_right]
  have h2 : ‖slopeVec P ξ v - slopeVec P ξ' v‖ =
      |inner ℝ (spaceTimeVector 0 (projection P v)) (ξ - ξ')| := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, hv, mul_one]
  have e : slopeVec P ξ w - V0 = (slopeVec P ξ w - slopeVec P ξ v) +
      (slopeVec P ξ v - slopeVec P ξ' v) + (slopeVec P ξ' v - V0) := by abel
  rw [e]
  have t1 := norm_add_le ((slopeVec P ξ w - slopeVec P ξ v) + (slopeVec P ξ v - slopeVec P ξ' v))
    (slopeVec P ξ' v - V0)
  have t2 := norm_add_le (slopeVec P ξ w - slopeVec P ξ v) (slopeVec P ξ v - slopeVec P ξ' v)
  linarith

/-- (PB4) The slope chain: along a chain of laws `μ 0 = δ_{x0}`, `μ m = δ_{x1}` of unit directions, the slope
vector at the end is bounded by the sum of the angle costs and the slope switch terms (`crossNorm_chain_w`
with slopes). The slope used at step `t` is `sl t`. -/
theorem slope_chain_w {d : ℕ} (P : CoordinateProj d) (m : ℕ) (μ : ℕ → Measure Pos)
    [∀ t, IsProbabilityMeasure (μ t)] (sl : ℕ → Space (d+1)) (hsl : ∀ t, ‖sl t‖ ≤ 1)
    (x0 x1 : Pos) (hx0 : ‖x0‖ = 1) (hunit : ∀ t, ∀ᵐ v ∂(μ t), ‖v‖ = 1)
    (h0 : μ 0 = Measure.dirac x0) (hm : μ m = Measure.dirac x1) :
    ‖slopeVec P (sl m) x1 - slopeVec P (sl 0) x0‖ ≤
      ∑ t ∈ Finset.range m, ((∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t)) +
        ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t)) := by
  set V0 := slopeVec P (sl 0) x0 with hV0
  let g : ℕ → Pos → ℝ := fun t w => ‖slopeVec P (sl t) w - V0‖
  let s : ℕ → Pos → ℝ := fun t v =>
    |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)|
  let k : ℕ → Pos → Pos → ℝ := fun _ v w => crossNorm v w
  have hgc : ∀ t, Continuous (g t) := fun t =>
    ((slopeVec_cont P (sl t)).sub continuous_const).norm
  have hsc : ∀ t, Continuous (s t) := fun t =>
    (((stv_proj_cont P).inner (𝕜 := ℝ) continuous_const).abs)
  have hkc : ∀ t, Continuous (fun q : Pos × Pos => k t q.1 q.2) := fun _ => crossNorm_continuous_w
  have hV0n : ‖V0‖ ≤ 1 := slopeVec_norm_le P (hsl 0) hx0
  have hgb : ∀ t, ∀ᵐ w ∂(μ t), ‖g t w‖ ≤ 2 := by
    intro t
    filter_upwards [hunit t] with w hw
    have h1 := slopeVec_norm_le P (hsl t) hw
    have h2 := norm_sub_le (slopeVec P (sl t) w) V0
    show ‖‖slopeVec P (sl t) w - V0‖‖ ≤ 2
    rw [norm_norm]
    linarith
  have hgi : ∀ t, Integrable (g t) (μ t) := fun t =>
    Integrable.mono' (integrable_const (2:ℝ)) (hgc t).aestronglyMeasurable (hgb t)
  have hsi : ∀ t, Integrable (s t) (μ t) := fun t => by
    refine Integrable.mono' (integrable_const (2:ℝ)) (hsc t).aestronglyMeasurable ?_
    filter_upwards [hunit t] with v hv
    have h1 := (StressChord.projection_norms P v 0).2.1
    rw [hv] at h1
    have h2 : ‖sl (t+1) - sl t‖ ≤ 2 := by
      have := norm_sub_le (sl (t+1)) (sl t)
      linarith [hsl (t+1), hsl t]
    have h3 := abs_real_inner_le_norm (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)
    show ‖|inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs]
    calc _ ≤ ‖spaceTimeVector 0 (projection P v)‖ * ‖sl (t+1) - sl t‖ := h3
      _ ≤ 1 * 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 := by norm_num
  have hprod : ∀ t, ∀ᵐ q ∂((μ t).prod (μ (t+1))), ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 := by
    intro t
    have hm1 : MeasurableSet {q : Pos × Pos | ‖q.1‖ = 1} :=
      (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet
    have hm2 : MeasurableSet {q : Pos × Pos | ‖q.2‖ = 1} :=
      (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const).measurableSet
    have e1 : ∀ᵐ q ∂((μ t).prod (μ (t+1))), ‖q.1‖ = 1 :=
      (Measure.ae_prod_iff_ae_ae hm1).2 ((hunit t).mono fun v hv => ae_of_all _ fun w => hv)
    have e2 : ∀ᵐ q ∂((μ t).prod (μ (t+1))), ‖q.2‖ = 1 :=
      (Measure.ae_prod_iff_ae_ae hm2).2 (ae_of_all _ fun v => (hunit (t+1)))
    exact e1.and e2
  have hki : ∀ t, Integrable (fun q : Pos × Pos => k t q.1 q.2) ((μ t).prod (μ (t+1))) := by
    intro t
    refine Integrable.mono' (integrable_const (1:ℝ)) crossNorm_continuous_w.aestronglyMeasurable ?_
    filter_upwards [hprod t] with q hq
    simpa [Real.norm_eq_abs, k] using crossNorm_le_one_unit_w q.1 q.2 hq.1 hq.2
  have hstep : ∀ t, ∀ᵐ v ∂(μ t), ∀ᵐ w ∂(μ (t+1)),
      g (t+1) w ≤ k t v w + s t v + g t v := by
    intro t
    filter_upwards [hunit t] with v hv
    filter_upwards [hunit (t+1)] with w hw
    exact slopeVec_step P (hsl (t+1)) hv hw V0
  have key := chain_induction_w μ g s k hgc hsc hkc hgi hsi hki hstep m
  rw [hm, h0, integral_dirac, integral_dirac] at key
  have hz : ‖V0 - V0‖ = 0 := by rw [sub_self, norm_zero]
  have key' : ‖slopeVec P (sl m) x1 - V0‖ ≤ ‖V0 - V0‖ +
      ∑ t ∈ Finset.range m, ((∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t)) +
        ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t)) := key
  linarith

end RepulsiveChaos

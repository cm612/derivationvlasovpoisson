module

public import RieszChaos.ProofsB.Cut.SwcMixedBall

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Metric S7
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- The three mixed ball bounds with an arbitrary one-row fibre event.
The velocity inverse gives the gain when both position balls are small. -/
theorem cut_swc_two_ball {ρ : Phase → ℝ} (hm : Measurable ρ)
    {X : Phase → Pos} (hX : Measurable X) {G : Set Phase} (hG : MeasurableSet G)
    {u : ℝ} (hu : 0 < u)
    (hpos : ∀ v x y : Pos, (x,v) ∈ G → (y,v) ∈ G →
      dist x y ≤ 4 * dist (X (x,v)) (X (y,v)))
    (hvel : ∀ x v w : Pos, (x,v) ∈ G → (x,w) ∈ G →
      dist v w ≤ (4 / u) * dist (X (x,v)) (X (x,w)))
    {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ z, ρ z ≤ C * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    (p ζ : Pos) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    oneParticleMeasure ρ ((G ∩ X ⁻¹' closedBall p r) ∩ Prod.fst ⁻¹' closedBall ζ R) ≤
      ENNReal.ofReal ((51200 * C * (1 + dirichletI2)) *
        min (r ^ 3) (min (R ^ 3) (r ^ 3 * R ^ 3 / u ^ 3))) := by
  let μ := oneParticleMeasure ρ
  let A := (G ∩ X ⁻¹' closedBall p r) ∩ Prod.fst ⁻¹' closedBall ζ R
  let V := fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
  let K := 51200 * C * (1 + dirichletI2)
  have hI := dirichletI2_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hV (v : Pos) : 0 ≤ V v := by dsimp [V]; positivity
  have hv1 (v : Pos) : V v ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
  have hρ' (z : Phase) : ρ z ≤ C := (hρ z).trans (mul_le_of_le_one_right hC (hv1 z.2))
  have h₀ : μ A ≤ ENNReal.ofReal (K * r ^ 3) := by
    refine ((measure_mono inter_subset_left).trans (cut_chart_fiber_volume hm hX hG hpos p hr hC hρ)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [K]
    nlinarith [mul_nonneg hC hI]
  have h₁ : μ A ≤ ENNReal.ofReal (K * R ^ 3) := by
    let B : Set Phase := Prod.fst ⁻¹' closedBall ζ R
    have hB : MeasurableSet B := measurable_fst isClosed_closedBall.measurableSet
    have hVint : (∫⁻ v : Pos, ENNReal.ofReal (V v) ∂volume) = ENNReal.ofReal dirichletI2 :=
      (ofReal_integral_eq_lintegral_ofReal dirichletI2_integrable (ae_of_all _ hV)).symm
    have hIbound : ∀ x : Pos,
        (∫⁻ v : Pos, B.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) ∂volume) ≤
          (closedBall ζ R).indicator (fun _ => ENNReal.ofReal (C * dirichletI2)) x := by
      intro x
      by_cases hx : x ∈ closedBall ζ R
      · rw [indicator_of_mem hx]
        have hEq (v : Pos) : B.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) =
            ENNReal.ofReal (ρ (x,v)) := indicator_of_mem (show (x,v) ∈ B from hx) _
        simp_rw [hEq]
        refine (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hρ (x,v))).trans_eq ?_
        simp_rw [velocity, ← show ∀ v : Pos, V v = (1+‖v‖^2)^(-2:ℝ) from fun _ => rfl,
          ENNReal.ofReal_mul hC]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hVint]
      · rw [indicator_of_notMem hx]
        have hEq (v : Pos) : B.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) = 0 :=
          indicator_of_notMem (show (x,v) ∉ B from hx) _
        simp [hEq]
    calc
      _ ≤ μ B := measure_mono inter_subset_right
      _ = ∫⁻ x : Pos, ∫⁻ v : Pos, B.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) := by
        unfold μ
        rw [oneParticleMeasure_apply hB, ← lintegral_indicator hB, Measure.volume_eq_prod]
        exact lintegral_prod _ (hm.ennreal_ofReal.indicator hB).aemeasurable
      _ ≤ ∫⁻ x : Pos, (closedBall ζ R).indicator (fun _ => ENNReal.ofReal (C * dirichletI2)) x :=
        lintegral_mono hIbound
      _ = ENNReal.ofReal (C * dirichletI2) * volume (closedBall ζ R) := by
        rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
      _ ≤ ENNReal.ofReal (K * R ^ 3) := by
        refine (mul_le_mul' le_rfl (volume_closedBall_le_ofReal ζ hR)).trans ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hC hI)]
        apply ENNReal.ofReal_le_ofReal
        have hk : C * dirichletI2 * 10 ≤ K := by
          dsimp [K]
          nlinarith [mul_nonneg hC hI]
        nlinarith [mul_le_mul_of_nonneg_right hk (pow_nonneg hR 3)]
  have h₂ : μ A ≤ ENNReal.ofReal (K * (r ^ 3 * R ^ 3 / u ^ 3)) := by
    refine (cut_swc_mixed_ball hm hX hG hu hvel hC hρ' p ζ hr hR).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow, div_pow, ← mul_div_assoc, mul_comm (R ^ 3)]
    exact mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [mul_nonneg hC hI]) (by positivity)
  change μ A ≤ ENNReal.ofReal (K * min (r ^ 3) (min (R ^ 3) (r ^ 3 * R ^ 3 / u ^ 3)))
  simp only [mul_min_of_nonneg _ _ hK, ENNReal.ofReal_min]
  exact le_min h₀ (le_min h₁ h₂)

end RieszChaos.ProofsB

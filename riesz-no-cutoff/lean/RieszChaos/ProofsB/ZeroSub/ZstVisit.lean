module

public import RieszChaos.ProofsB.ShellVisits
public import RieszChaos.ProofsB.FlatCentring
public import RieszChaos.ProofsB.FlatVlasovFrame
public import RieszChaos.ProofsB.FlatOperatorBounds

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

theorem zst_trajectory_position_taylor
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : FlatProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  obtain ⟨K, hK⟩ := FlatM4.pr_G_lipschitz hα hbase
  let L : ℝ := K
  have hL0 : 0 ≤ L := K.coe_nonneg
  have hL (r : ℝ) (hr : r ∈ profileTimeInterval T) (x y : Pos) :
      ‖rieszField α f r x - rieszField α f r y‖ ≤ L * ‖x - y‖ := by
    have hc := (hK r).dist_le_mul x y
    simpa only [dist_eq_norm, FlatM4.pr_G, flowClamp, min_eq_right hr.2, max_eq_right hr.1] using hc
  refine ⟨L, hL0, fun r hr r' hr' hLr x v₁ v₂ => ?_⟩
  rcases le_total r r' with hrr | hrr
  · have habs : |r' - r| = r' - r := abs_of_nonneg (sub_nonneg.mpr hrr)
    have h := trajectory_position_taylor_forward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h
  · have habs : |r' - r| = r - r' := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrr)]; ring
    have h := trajectory_position_taylor_backward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h

/-- One-time spatial mass bound: the visit probability at a single time is `O(a³)`. -/
theorem zst_visit_bound_one_time
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : FlatProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
        vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} ≤
          ENNReal.ofReal (C * a ^ 3) := by
  obtain ⟨R, hR0, hR⟩ := fc_spatialDensity_bound hbase
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hV, ENNReal.ofReal_toReal hUfin]
  refine ⟨R * V, mul_nonneg hR0 hV0, fun r hr a ha z' => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩; linarith [hr.1, hr.2]
  set x₀ : Pos := position (Φ r 0 z') with hx₀
  set A : Set Phase := {w : Phase | ‖position w - x₀‖ ≤ a} with hA
  have hAmeas : MeasurableSet A :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      measurableSet_Iic)
  have hpush : vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} = vlasovMeasure f r A := by
    have hpre : {z : Phase | ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} =
        (Φ r 0) ⁻¹' A := by
      ext z; simp [A, x₀]
    rw [hpre]
    exact (hframe.pushes_measure r hr).measure_preimage hAmeas.nullMeasurableSet
  rw [hpush]
  have hfmeas : Measurable (fun w : Phase => ENNReal.ofReal (f r w)) :=
    (hbase.schwartz.contDiff r hr).continuous.measurable.ennreal_ofReal
  have hprod : ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (f r w)) w
        ∂(volume : Measure Phase) =
      ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f r w)) (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact lintegral_prod _ (hfmeas.indicator hAmeas).aemeasurable
  have hsec_le : ∀ x : Pos,
      (∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f r w)) (x, v)
        ∂(volume : Measure Pos)) ≤
        (Metric.closedBall x₀ a).indicator (fun _ => ENNReal.ofReal R) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (f r w)) (x, v) =
            ENNReal.ofReal (f r (x, v)) := by
        intro v
        rw [Set.indicator_of_mem]
        have hnorm : ‖x - x₀‖ ≤ a := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx; exact hx
        simpa [A, position] using hnorm
      simp_rw [hval]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hbase.classical.spatialDensity_integrable r hr x)
        (Filter.Eventually.of_forall fun v => hbase.nonnegative r hr (x, v))]
      have hnonneg : 0 ≤ spatialDensity f r x :=
        integral_nonneg fun v => hbase.nonnegative r hr (x, v)
      refine ENNReal.ofReal_le_ofReal ?_
      exact (le_abs_self _).trans (hR r hr x)
    · rw [Set.indicator_of_notMem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (f r w)) (x, v) = 0 := by
        intro v
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [A, position] using hmem
      simp_rw [hval]
      simp
  have hcalc : vlasovMeasure f r A ≤
      ENNReal.ofReal ((R * V) * a ^ 3) := by
    calc vlasovMeasure f r A
        = ∫⁻ w in A, ENNReal.ofReal (f r w) ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, withDensity_apply _ hAmeas]
      _ = ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (f r w)) w
            ∂(volume : Measure Phase) := (lintegral_indicator hAmeas _).symm
      _ = ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f r w)) (x, v)
            ∂(volume : Measure Pos) ∂(volume : Measure Pos) := hprod
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => ENNReal.ofReal R) x
            ∂(volume : Measure Pos) := lintegral_mono hsec_le
      _ = ENNReal.ofReal R * (volume : Measure Pos) (Metric.closedBall x₀ a) :=
          lintegral_indicator_const (measurableSet_closedBall) _
      _ = ENNReal.ofReal R * (ENNReal.ofReal (a ^ 3) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by
          rw [Measure.addHaar_closedBall (volume : Measure Pos) x₀ ha.le,
            finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal R * (ENNReal.ofReal (a ^ 3) * ENNReal.ofReal V) := by
          rw [hUeq]
      _ = ENNReal.ofReal ((R * V) * a ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR0]
          congr 1; ring
  exact hcalc

/-- Short-time two-time visit bound `O(a^6 / |r-r'|^3)` from the Taylor estimate. -/
theorem zst_visit_bound_ratio_of_taylor
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : FlatProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            ENNReal.ofReal (C * (a ^ 6 / |r' - r| ^ 3)) := by
  obtain ⟨M, hM1, hM⟩ := FlatM4.flat_value_le_bound hbase
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨M * (64 * V ^ 2), mul_nonneg hM0 (by positivity), fun r hr r' hr' hrr hLs a ha ha1 z' => ?_⟩
  rw [vlasov_visit_preimage hframe hr hr' a z']
  set x₀ : Pos := position (Φ r 0 z')
  set x₁ : Pos := position (Φ r' 0 z')
  set B : Set Phase := {w : Phase |
      ‖position w - x₀‖ ≤ a ∧ ‖position (Φ r' r w) - x₁‖ ≤ a} with hB
  change vlasovMeasure f r B ≤
    ENNReal.ofReal (M * (64 * V ^ 2) * (a ^ 6 / |r' - r| ^ 3))
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    flow_two_time_continuous hframe hr hr'
  have hmeas1 : Measurable (fun w : Phase => ‖position w - x₀‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - x₁‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvol := volume_visit_set_le (hframe := hframe) (L := L) hL0 hTaylor hr hr' hrr hLs ha z'
  have hvol' : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) := by
    simpa only [B, hB, x₀, x₁, hV] using hvol
  calc vlasovMeasure f r B
      = ∫⁻ w in B, ENNReal.ofReal (f r w) ∂(volume : Measure Phase) := by
        rw [vlasovMeasure, withDensity_apply _ hBmeas]
    _ ≤ ∫⁻ w in B, ENNReal.ofReal M ∂(volume : Measure Phase) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hM r hr w)
    _ = ENNReal.ofReal M * (volume : Measure Phase) B := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) :=
        mul_le_mul_of_nonneg_left hvol' zero_le
    _ = ENNReal.ofReal (M * (64 * V ^ 2) * (a ^ 6 / |r' - r| ^ 3)) := by
        rw [← ENNReal.ofReal_mul hM0]
        congr 1
        ring

/-- Short-time visit estimate in the `visitBound` form of `ShellVisitsAux`:
uniform constant `C`, threshold `u₀ > 0`, and for `|r' - r| ≤ u₀` the bound
`C * visitBound a |r' - r|` (namely `C a³` if `u ≤ a`, `C a⁶/u³` if `u ≥ a`,
and `C a³` at `u = 0`). -/
theorem zst_visit_bound_short
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : FlatProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        |r' - r| ≤ u₀ →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          vlasovMeasure f 0 {z : Phase |
              ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
              ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
            ENNReal.ofReal (C * visitBound a |r' - r|) := by
  obtain ⟨L, hL0, hTaylor⟩ := zst_trajectory_position_taylor hα hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := zst_visit_bound_one_time hbase hframe
  obtain ⟨C2, hC20, hC2⟩ := zst_visit_bound_ratio_of_taylor hbase hframe L hL0 hTaylor
  set C : ℝ := max C1 C2 with hCdef
  have hC0 : 0 ≤ C := le_trans hC10 (le_max_left _ _)
  have hC1le : C1 ≤ C := le_max_left _ _
  have hC2le : C2 ≤ C := le_max_right _ _
  refine ⟨C, hC0, (L + 1)⁻¹, by positivity, ?_, ?_⟩
  · rw [inv_le_one₀ (by linarith [hL0])]
    linarith
  intro r hr r' hr' hshort a ha ha1 z'
  set u : ℝ := |r' - r| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hLs : L * u ^ 2 ≤ 1 := by
    have hu_le : u ≤ (L + 1)⁻¹ := hshort
    have hsq : u ^ 2 ≤ ((L + 1)⁻¹) ^ 2 := by
      simpa using pow_le_pow_left₀ hu0 hu_le (2 : ℕ)
    have hLmul : L * u ^ 2 ≤ L * ((L + 1)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hL0
    have hEq : L * ((L + 1)⁻¹) ^ 2 = L / (L + 1) ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]
    have hle : L / (L + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg L, hL0]
    exact hLmul.trans (hEq ▸ hle)
  have hcube_set : {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ⊆
      {z : Phase | ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} :=
    fun z hz => hz.1
  have hcube : vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
      ENNReal.ofReal (C * a ^ 3) := by
    calc vlasovMeasure f 0 {z : Phase |
          ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
          ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a}
        ≤ vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} := measure_mono hcube_set
      _ ≤ ENNReal.ofReal (C1 * a ^ 3) := hC1 r hr a ha z'
      _ ≤ ENNReal.ofReal (C * a ^ 3) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right hC1le (by positivity)
  by_cases hu0eq : u = 0
  · rw [hu0eq, visitBound_zero]
    exact hcube
  · rw [visitBound_of_ne hu0eq]
    have hrr : r ≠ r' := by
      intro h; apply hu0eq; simp [hu, h]
    have hratio : vlasovMeasure f 0 {z : Phase |
          ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
          ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
        ENNReal.ofReal (C * (a ^ 6 / u ^ 3)) := by
      calc vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
            ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a}
          ≤ ENNReal.ofReal (C2 * (a ^ 6 / |r' - r| ^ 3)) :=
            hC2 r hr r' hr' hrr (by simpa [hu] using hLs) a ha ha1 z'
        _ ≤ ENNReal.ofReal (C * (a ^ 6 / u ^ 3)) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_right hC2le (by positivity)
    rw [mul_min_of_nonneg _ _ hC0]
    rw [ENNReal.ofReal_min]
    exact le_min hcube hratio


#print axioms zst_trajectory_position_taylor
#print axioms zst_visit_bound_one_time
#print axioms zst_visit_bound_ratio_of_taylor
#print axioms zst_visit_bound_short

end RieszChaos.ProofsB

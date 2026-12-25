module

public import RieszChaos.ProofsB.N2.N2Defs
public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.ProofsB.DensityBounds

/-!
# N2: visit bounds for the shifted Vlasov flow

This file provides the one-time, initial-ball and two-time visit bounds for the
characteristics `Φ_{r,s}` issued at a time `s`, with respect to the time-`s`
marginal `vlasovMeasure f s`.  The two-radius volume estimate of TeX 440–445
is proved directly, in the formulation needed for the annular kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal NNReal

namespace RieszChaos.N2

open RieszChaos RieszChaos.ProofsB

/-- Real volume of the unit ball in `Pos = ℝ³`. -/
noncomputable def V3 : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal

lemma V3_nonneg : 0 ≤ V3 := ENNReal.toReal_nonneg

lemma ofReal_V3 : ENNReal.ofReal V3 = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
  rw [V3, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-! ## Measure preservation for shifted times -/

/-- The shifted characteristic `Φ_{r,s}` pushes `vlasovMeasure f s` forward to
`vlasovMeasure f r`. -/
lemma measurePreserving_shifted {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r s : ℝ}
    (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T) :
    MeasurePreserving (Φ r s) (vlasovMeasure f s) (vlasovMeasure f r) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hr.1, hr.2]
  have hfun : (Φ r s : Phase → Phase) = (Φ r 0) ∘ (Φ 0 s) := by
    funext z
    exact (hframe.characteristics.composition r hr 0 h0 s hs z).symm
  rw [hfun]
  exact (hframe.pushes_measure r hr).comp (hframe.pushes_measure_backward s hs)

lemma continuous_flow_shifted {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r s : ℝ}
    (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ r s z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hr.1, hr.2]
  have hfun : (fun z : Phase => Φ r s z) = fun z => Φ r 0 (Φ 0 s z) := by
    funext z
    exact (hframe.characteristics.composition r hr 0 h0 s hs z).symm
  rw [hfun]
  exact (flow_space_continuous hframe hr).comp (flow_space_continuous_backward hframe hs)

/-! ## Initial and later one-time visit bounds -/

/-- The time-`s` marginal assigns mass `O(b³)` to the initial spatial ball of
radius `b` around a fixed point. -/
lemma measure_initialBall_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ b : ℝ, 0 < b → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase | ‖position z - position z'‖ ≤ b} ≤
        C * b ^ 3 := by
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hbase.toC2
  have hV0 : 0 ≤ V3 := V3_nonneg
  refine ⟨R * V3, mul_nonneg hR0 hV0, fun s hs b hb z' => ?_⟩
  set A : Set Phase := {z : Phase | ‖position z - position z'‖ ≤ b} with hA
  have hAmeas : MeasurableSet A :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      measurableSet_Iic)
  have hfmeas : Measurable (fun w : Phase => ENNReal.ofReal (f s w)) :=
    (hbase.schwartz.contDiff s hs).continuous.measurable.ennreal_ofReal
  have hprod : ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (f s w)) w
        ∂(volume : Measure Phase) =
      ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f s w)) (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact lintegral_prod _ (hfmeas.indicator hAmeas).aemeasurable
  have hsec_le : ∀ x : Pos,
      (∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f s w)) (x, v)
        ∂(volume : Measure Pos)) ≤
        (Metric.closedBall (position z') b).indicator (fun _ => ENNReal.ofReal R) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (position z') b
    · rw [Set.indicator_of_mem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (f s w)) (x, v) =
            ENNReal.ofReal (f s (x, v)) := by
        intro v
        rw [Set.indicator_of_mem]
        have hnorm : ‖x - position z'‖ ≤ b := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          simpa [dist_eq_norm] using hx
        simpa [A, position] using hnorm
      simp_rw [hval]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hbase.classical.spatialDensity_integrable s hs x)
        (Filter.Eventually.of_forall fun v => (hbase.positive s hs (x, v)).le)]
      have hnonneg : 0 ≤ spatialDensity f s x :=
        integral_nonneg fun v => (hbase.positive s hs (x, v)).le
      refine ENNReal.ofReal_le_ofReal ?_
      exact (le_abs_self _).trans (hR s hs x)
    · rw [Set.indicator_of_notMem hx]
      have hval : ∀ v : Pos,
          A.indicator (fun w : Phase => ENNReal.ofReal (f s w)) (x, v) = 0 := by
        intro v
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [A, position] using hmem
      simp_rw [hval]
      simp
  have hcalc : vlasovMeasure f s A ≤ ENNReal.ofReal ((R * V3) * b ^ 3) := by
    calc vlasovMeasure f s A
        = ∫⁻ w in A, ENNReal.ofReal (f s w) ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, withDensity_apply _ hAmeas]
      _ = ∫⁻ w : Phase, A.indicator (fun w => ENNReal.ofReal (f s w)) w
            ∂(volume : Measure Phase) := (lintegral_indicator hAmeas _).symm
      _ = ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun w => ENNReal.ofReal (f s w)) (x, v)
            ∂(volume : Measure Pos) ∂(volume : Measure Pos) := hprod
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall (position z') b).indicator (fun _ => ENNReal.ofReal R) x
            ∂(volume : Measure Pos) := lintegral_mono hsec_le
      _ = ENNReal.ofReal R * (volume : Measure Pos) (Metric.closedBall (position z') b) :=
          lintegral_indicator_const (measurableSet_closedBall) _
      _ = ENNReal.ofReal R * (ENNReal.ofReal (b ^ 3) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by
          rw [Measure.addHaar_closedBall (volume : Measure Pos) (position z') hb.le,
            finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal R * (ENNReal.ofReal (b ^ 3) * ENNReal.ofReal V3) := by
          rw [ofReal_V3]
      _ = ENNReal.ofReal ((R * V3) * b ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR0]
          congr 1; ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hR0 hV0) (by positivity)) hcalc

/-- One-time visit bound at a later time `r` for the measure `f_s dz`. -/
lemma measure_laterBall_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
      ∀ a : ℝ, 0 < a → ∀ z' : Phase,
        (vlasovMeasure f s).real {z : Phase |
            ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ C * a ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := measure_initialBall_le (α := α) (T := T) hbase
  refine ⟨C, hC0, fun s hs r hr a ha z' => ?_⟩
  set A : Set Phase := {w : Phase | ‖position w - position (Φ r s z')‖ ≤ a}
  have hAmeas : MeasurableSet A :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable measurableSet_Iic)
  have hmp : MeasurePreserving (Φ r s) (vlasovMeasure f s) (vlasovMeasure f r) :=
    measurePreserving_shifted hframe hr hs
  have hpre : {z : Phase | ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} =
      (Φ r s) ⁻¹' A := by
    ext z; simp [A]
  have hEq : vlasovMeasure f s {z : Phase |
      ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} = vlasovMeasure f r A := by
    rw [hpre]
    exact hmp.measure_preimage hAmeas.nullMeasurableSet
  have hrealEq : (vlasovMeasure f s).real {z : Phase |
      ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} = (vlasovMeasure f r).real A := by
    rw [measureReal_def, measureReal_def, hEq]
  rw [hrealEq]
  exact hC r hr a ha (Φ r s z')


/-! ## Two-radius volume estimate for the shifted flow -/

/-- Volume of the two-time visit set
`{w : |x(w) - x(z')| ≤ b, |x_r(w) - x_r(z')| ≤ a}` for the flow issued at `s`,
with the fibre estimate from the short-time Taylor formula. -/
lemma volume_visit_two_radius_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T)
    (hrs : r ≠ s) (hLs : L * |r - s| ^ 2 ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z' : Phase) :
    (volume : Measure Phase) {w : Phase |
        ‖position w - position z'‖ ≤ b ∧
        ‖position (Φ r s w) - position (Φ r s z')‖ ≤ a} ≤
      ENNReal.ofReal (64 * V3 ^ 2 * (a ^ 3 * b ^ 3 / |r - s| ^ 3)) := by
  set d : ℝ := r - s with hddef
  have hd : d ≠ 0 := by
    intro h0; apply hrs; linarith
  have hcont : Continuous (fun w : Phase => Φ r s w) := continuous_flow_shifted hframe hr hs
  set B : Set Phase := {w : Phase |
      ‖position w - position z'‖ ≤ b ∧
      ‖position (Φ r s w) - position (Φ r s z')‖ ≤ a} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - position z'‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r s w) - position (Φ r s z')‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvolB : (volume : Measure Phase) B =
      ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact Measure.prod_apply hBmeas
  set Vb : ℝ≥0∞ :=
    ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ)) *
      (volume : Measure Pos) (Metric.ball (0 : Pos) 1) with hVb
  have hsec : ∀ x : Pos,
      (volume : Measure Pos) (Prod.mk x ⁻¹' B) ≤
        (Metric.closedBall (position z') b).indicator (fun _ => Vb) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (position z') b
    · rw [Set.indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' B ⊆
          {v : Pos | ‖position (Φ r s (x, v)) - position (Φ r s z')‖ ≤ a} := by
        intro v hv
        exact hv.2
      refine (measure_mono hsub).trans ?_
      have hF : ∀ v₁ v₂ : Pos,
          ‖position (Φ r s (x, v₁)) - position (Φ r s (x, v₂)) -
              (r - s) • (v₁ - v₂)‖ ≤
            (L / 2) * |r - s| ^ 3 * ‖v₁ - v₂‖ :=
        fun v₁ v₂ => hTaylor s hs r hr hLs x v₁ v₂
      have h := volume_preimage_closedBall_le (F := fun v : Pos => position (Φ r s (x, v)))
        (s := r - s) (L := L) (a := a) (y := position (Φ r s z'))
        (by simpa [hddef] using hd) ha.le hL0 (by simpa [hddef] using hLs) hF
      simpa [Vb] using h
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' B = ∅ := by
        ext v
        simp only [hB, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hcond _
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hcond
      rw [hempty, measure_empty]
  have hmono : ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) ≤
      ∫⁻ x : Pos, (Metric.closedBall (position z') b).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) :=
    lintegral_mono hsec
  have hind : ∫⁻ x : Pos, (Metric.closedBall (position z') b).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) = Vb * (volume : Measure Pos) (Metric.closedBall (position z') b) :=
    lintegral_indicator_const (measurableSet_closedBall) Vb
  have hcl : (volume : Measure Pos) (Metric.closedBall (position z') b) =
      ENNReal.ofReal (b ^ (3 : ℕ)) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    have h := Measure.addHaar_closedBall (volume : Measure Pos) (position z') hb.le
    rw [finrank_euclideanSpace_fin] at h
    exact h
  calc (volume : Measure Phase) B
      = ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := hvolB
    _ ≤ ∫⁻ x : Pos, (Metric.closedBall (position z') b).indicator (fun _ => Vb) x
          ∂(volume : Measure Pos) := hmono
    _ = Vb * (volume : Measure Pos) (Metric.closedBall (position z') b) := hind
    _ = (ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ)) *
          (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) *
        (ENNReal.ofReal (b ^ (3 : ℕ)) *
          (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by rw [hcl]
    _ = ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ)) * ENNReal.ofReal V3 *
        (ENNReal.ofReal (b ^ (3 : ℕ)) * ENNReal.ofReal V3) := by rw [ofReal_V3]
    _ = ENNReal.ofReal (64 * V3 ^ 2 * (a ^ 3 * b ^ 3 / |r - s| ^ 3)) := by
        have hV : (0 : ℝ) ≤ V3 := V3_nonneg
        have hA : (0 : ℝ) ≤ (4 * a / |r - s|) ^ (3 : ℕ) := by positivity
        have hB : (0 : ℝ) ≤ (b ^ (3 : ℕ)) := by positivity
        calc ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ)) * ENNReal.ofReal V3 *
              (ENNReal.ofReal (b ^ (3 : ℕ)) * ENNReal.ofReal V3)
            = ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ)) *
                (ENNReal.ofReal V3 * (ENNReal.ofReal (b ^ (3 : ℕ)) * ENNReal.ofReal V3)) := by
              rw [mul_assoc]
          _ = ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ)) *
                (ENNReal.ofReal V3 * ENNReal.ofReal (b ^ (3 : ℕ) * V3)) := by
              rw [← ENNReal.ofReal_mul hB]
          _ = ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ)) *
                ENNReal.ofReal (V3 * (b ^ (3 : ℕ) * V3)) := by
              rw [← ENNReal.ofReal_mul hV]
          _ = ENNReal.ofReal ((4 * a / |r - s|) ^ (3 : ℕ) *
                (V3 * (b ^ (3 : ℕ) * V3))) := by
              rw [← ENNReal.ofReal_mul hA]
          _ = ENNReal.ofReal (64 * V3 ^ 2 * (a ^ 3 * b ^ 3 / |r - s| ^ 3)) := by
              congr 1
              have hne : |r - s| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hrs)
              field_simp
              ring

/-- Two-radius ratio bound for the shifted visit set, in real form. -/
lemma visit_ratio_two_radius_shifted
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
        r ≠ s → |r - s| ≤ u₀ →
        ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → ∀ z' : Phase,
          (vlasovMeasure f s).real {z : Phase |
              ‖position z - position z'‖ ≤ b ∧
              ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤
            C * (a ^ 3 * b ^ 3 / |r - s| ^ 3) := by
  obtain ⟨L, hL0, hTaylor⟩ := trajectory_position_taylor hbase hframe
  obtain ⟨M, hM0, hM⟩ := density_value_bound_of_baseProfile hbase
  set C : ℝ := M * (64 * V3 ^ 2) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hV0 : 0 ≤ V3 := V3_nonneg
  refine ⟨C, hC0, (L + 1)⁻¹, by positivity, ?_, ?_⟩
  · rw [inv_le_one₀ (by linarith)]
    linarith
  intro s hs r hr hrs hshort a b ha ha1 hb hb1 z'
  have hLs : L * |r - s| ^ 2 ≤ 1 := by
    have hu0 : 0 ≤ |r - s| := abs_nonneg _
    have hsq : |r - s| ^ 2 ≤ ((L + 1)⁻¹) ^ 2 := by
      simpa using pow_le_pow_left₀ hu0 hshort (2 : ℕ)
    have hLmul : L * |r - s| ^ 2 ≤ L * ((L + 1)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hL0
    have hEq : L * ((L + 1)⁻¹) ^ 2 = L / (L + 1) ^ 2 := by
      field_simp
    rw [hEq] at hLmul
    have hlt : L / (L + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [hL0]
    linarith
  set B : Set Phase := {z : Phase |
      ‖position z - position z'‖ ≤ b ∧
      ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} with hB
  have hcont : Continuous (fun z : Phase => Φ r s z) := continuous_flow_shifted hframe hr hs
  have hmeas1 : Measurable (fun z : Phase => ‖position z - position z'‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun z : Phase => ‖position (Φ r s z) - position (Φ r s z')‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvol := volume_visit_two_radius_le (f := f) hframe hL0 hTaylor hs hr hrs hLs ha hb z'
  have hmeasure : vlasovMeasure f s B ≤ ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r - s| ^ 3)) := by
    calc vlasovMeasure f s B
        = ∫⁻ z in B, ENNReal.ofReal (f s z) ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, withDensity_apply _ hBmeas]
      _ ≤ ∫⁻ z in B, ENNReal.ofReal M ∂(volume : Measure Phase) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hM s hs z)
      _ = ENNReal.ofReal M * (volume : Measure Phase) B := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (64 * V3 ^ 2 * (a ^ 3 * b ^ 3 / |r - s| ^ 3)) :=
          mul_le_mul_of_nonneg_left hvol zero_le
      _ = ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r - s| ^ 3)) := by
          rw [← ENNReal.ofReal_mul hM0, hCdef]
          congr 1; ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hC0 (div_nonneg (by positivity) (by positivity))) hmeasure



end RieszChaos.N2

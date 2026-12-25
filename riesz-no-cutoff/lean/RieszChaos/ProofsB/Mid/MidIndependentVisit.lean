module

public import RieszChaos.ProofsB.N2.N2VisitCore

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- Independent spatial centers at the two times: the arbitrary initial
force center need not lie on the test trajectory. The N2 fibre proof
applies verbatim, using the two independent ball centers. -/
theorem mid_volume_visit_independent_centers_le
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
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ζ ξ : Pos) :
    (volume : Measure Phase) {w : Phase |
        ‖position w - ζ‖ ≤ b ∧
        ‖position (Φ r s w) - ξ‖ ≤ a} ≤
      ENNReal.ofReal (64 * V3 ^ 2 * (a ^ 3 * b ^ 3 / |r - s| ^ 3)) := by
  set d : ℝ := r - s with hddef
  have hd : d ≠ 0 := by
    intro h0; apply hrs; linarith
  have hcont : Continuous (fun w : Phase => Φ r s w) := continuous_flow_shifted hframe hr hs
  set B : Set Phase := {w : Phase |
      ‖position w - ζ‖ ≤ b ∧
      ‖position (Φ r s w) - ξ‖ ≤ a} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - ζ‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r s w) - ξ‖) :=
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
        (Metric.closedBall (ζ) b).indicator (fun _ => Vb) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (ζ) b
    · rw [Set.indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' B ⊆
          {v : Pos | ‖position (Φ r s (x, v)) - ξ‖ ≤ a} := by
        intro v hv
        exact hv.2
      refine (measure_mono hsub).trans ?_
      have hF : ∀ v₁ v₂ : Pos,
          ‖position (Φ r s (x, v₁)) - position (Φ r s (x, v₂)) -
              (r - s) • (v₁ - v₂)‖ ≤
            (L / 2) * |r - s| ^ 3 * ‖v₁ - v₂‖ :=
        fun v₁ v₂ => hTaylor s hs r hr hLs x v₁ v₂
      have h := volume_preimage_closedBall_le (F := fun v : Pos => position (Φ r s (x, v)))
        (s := r - s) (L := L) (a := a) (y := ξ)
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
      ∫⁻ x : Pos, (Metric.closedBall (ζ) b).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) :=
    lintegral_mono hsec
  have hind : ∫⁻ x : Pos, (Metric.closedBall (ζ) b).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) = Vb * (volume : Measure Pos) (Metric.closedBall (ζ) b) :=
    lintegral_indicator_const (measurableSet_closedBall) Vb
  have hcl : (volume : Measure Pos) (Metric.closedBall (ζ) b) =
      ENNReal.ofReal (b ^ (3 : ℕ)) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    have h := Measure.addHaar_closedBall (volume : Measure Pos) (ζ) hb.le
    rw [finrank_euclideanSpace_fin] at h
    exact h
  calc (volume : Measure Phase) B
      = ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := hvolB
    _ ≤ ∫⁻ x : Pos, (Metric.closedBall (ζ) b).indicator (fun _ => Vb) x
          ∂(volume : Measure Pos) := hmono
    _ = Vb * (volume : Measure Pos) (Metric.closedBall (ζ) b) := hind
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

/-- The corresponding joint probability estimate, uniform in both centers. -/
theorem mid_visit_independent_centers_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T,
        r ≠ s → |r - s| ≤ u₀ →
        ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → ∀ ζ ξ : Pos,
          (vlasovMeasure f s).real {z : Phase |
              ‖position z - ζ‖ ≤ b ∧
              ‖position (Φ r s z) - ξ‖ ≤ a} ≤
            C * (a ^ 3 * b ^ 3 / |r - s| ^ 3) := by
  obtain ⟨L, hL0, hTaylor⟩ := trajectory_position_taylor hbase hframe
  obtain ⟨M, hM0, hM⟩ := density_value_bound_of_baseProfile hbase
  set C : ℝ := M * (64 * V3 ^ 2) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hV0 : 0 ≤ V3 := V3_nonneg
  refine ⟨C, hC0, (L + 1)⁻¹, by positivity, ?_, ?_⟩
  · rw [inv_le_one₀ (by linarith)]
    linarith
  intro s hs r hr hrs hshort a b ha ha1 hb hb1 ζ ξ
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
      ‖position z - ζ‖ ≤ b ∧
      ‖position (Φ r s z) - ξ‖ ≤ a} with hB
  have hcont : Continuous (fun z : Phase => Φ r s z) := continuous_flow_shifted hframe hr hs
  have hmeas1 : Measurable (fun z : Phase => ‖position z - ζ‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun z : Phase => ‖position (Φ r s z) - ξ‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvol := mid_volume_visit_independent_centers_le (f := f) hframe hL0 hTaylor hs hr hrs hLs ha hb ζ ξ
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




end RieszChaos.ProofsB

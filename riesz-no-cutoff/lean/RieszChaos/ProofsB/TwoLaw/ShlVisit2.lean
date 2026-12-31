module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.ShlVisit2
public import RieszChaos.ProofsB.TwoLaw.ShellVisits

/-! Version for two laws of
`RieszChaos.ProofsB.ShlVisit2`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB

open RieszChaos

lemma shl_leb_two_radius_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {r r' : ℝ} (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (hrr : r ≠ r') (hLs : L * |r' - r| ^ 2 ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ x₁ : Pos) :
    (volume : Measure Phase) {w : Phase |
        ‖position w - x₀‖ ≤ a ∧ ‖position (Φ r' r w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
        (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
  have hsabs : 0 < |r' - r| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hrr))
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    flow_two_time_continuous_gen hframe hr hr'
  set B : Set Phase := {w : Phase |
      ‖position w - x₀‖ ≤ a ∧ ‖position (Φ r' r w) - x₁‖ ≤ b} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - x₀‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖position (Φ r' r w) - x₁‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvolB : (volume : Measure Phase) B =
      ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) =
      (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact Measure.prod_apply hBmeas
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hVdef
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hVdef, ENNReal.ofReal_toReal hUfin]
  set Vb : ℝ≥0∞ :=
    ENNReal.ofReal ((4 * b / |r' - r|) ^ (3 : ℕ)) *
      (volume : Measure Pos) (Metric.ball (0 : Pos) 1) with hVb
  have hsec : ∀ x : Pos,
      (volume : Measure Pos) (Prod.mk x ⁻¹' B) ≤
        (Metric.closedBall x₀ a).indicator (fun _ => Vb) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' B ⊆
          {v : Pos | ‖position (Φ r' r (x, v)) - x₁‖ ≤ b} := by
        intro v hv
        exact hv.2
      refine (measure_mono hsub).trans ?_
      have hF : ∀ v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ :=
        fun v₁ v₂ => hTaylor r hr r' hr' hLs x v₁ v₂
      have h := volume_preimage_closedBall_le (F := fun v : Pos => position (Φ r' r (x, v)))
        (s := r' - r) (L := L) (a := b) (y := x₁)
        (sub_ne_zero.mpr (Ne.symm hrr)) hb.le hL0 hLs hF
      simpa [Vb] using h
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' B = ∅ := by
        ext v
        simp only [hB, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hcond _
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hcond
      rw [hempty, measure_empty]
  have hmono : ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) ≤
      ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x ∂(volume : Measure Pos) :=
    lintegral_mono hsec
  have hind : ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) :=
    lintegral_indicator_const (measurableSet_closedBall) Vb
  have hcl : (volume : Measure Pos) (Metric.closedBall x₀ a) =
      ENNReal.ofReal (a ^ (3 : ℕ)) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    have h := Measure.addHaar_closedBall (volume : Measure Pos) x₀ ha.le
    rw [finrank_euclideanSpace_fin] at h
    exact h
  have hfinal : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
    calc (volume : Measure Phase) B
        = ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := hvolB
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
            ∂(volume : Measure Pos) := hmono
      _ = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) := hind
      _ = (ENNReal.ofReal ((4 * b / |r' - r|) ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) *
          (ENNReal.ofReal (a ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by rw [hcl]
      _ = ENNReal.ofReal ((4 * b / |r' - r|) ^ (3 : ℕ)) * ENNReal.ofReal V *
          (ENNReal.ofReal (a ^ (3 : ℕ)) * ENNReal.ofReal V) := by rw [hUeq]
      _ = ENNReal.ofReal (((4 * b / |r' - r|) ^ (3 : ℕ) * V) *
            (a ^ (3 : ℕ) * V)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
          congr 1
          field_simp
          ring
  exact hfinal

lemma shl_transfer_one_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ) {r r' : ℝ}
    (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T) (x : Pos) (b : ℝ) :
    vlasovMeasure lawD r {w : Phase | ‖position (Φ r' r w) - x‖ ≤ b} =
      vlasovMeasure lawD 0 {z : Phase | ‖position (Φ r' 0 z) - x‖ ≤ b} := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hcont0 : Continuous (fun z : Phase => Φ r' 0 z) :=
    flow_two_time_continuous_gen hframe h0 hr'
  have hm : Measurable (fun z : Phase => ‖position (Φ r' 0 z) - x‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont0).sub continuous_const)).measurable
  have hS : MeasurableSet {z : Phase | ‖position (Φ r' 0 z) - x‖ ≤ b} :=
    hm measurableSet_Iic
  have hpre : {w : Phase | ‖position (Φ r' r w) - x‖ ≤ b} =
      (Φ 0 r) ⁻¹' {z : Phase | ‖position (Φ r' 0 z) - x‖ ≤ b} := by
    ext w
    simp only [mem_ofPred_eq, mem_preimage]
    rw [hframe.characteristics.composition r' hr' 0 h0 r hr w]
  rw [hpre]
  exact ((hbase.lawD_pushes Φ hframe.characteristics r hr).2).measure_preimage hS.nullMeasurableSet

lemma shl_one_radius_bound_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure lawD r {w : Phase | ‖position (Φ r' r w) - x‖ ≤ b} ≤
          ENNReal.ofReal (C * b ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := visit_bound_one_time_gen hbase hframe
  refine ⟨C, hC0, fun r hr r' hr' x b hb => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hr'.1, hr'.2]⟩
  rw [shl_transfer_one_gen hbase hframe hr hr' x b]
  set z' : Phase := Φ 0 r' (x, 0) with hz'
  have hz : position (Φ r' 0 z') = x := by
    rw [hz', hframe.characteristics.composition r' hr' 0 h0 r' hr' (x, 0),
      hframe.characteristics.identity r' hr' (x, 0)]
    rfl
  have hset : {z : Phase | ‖position (Φ r' 0 z) - x‖ ≤ b} =
      {z : Phase | ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ b} := by
    simp only [hz]
  rw [hset]
  exact hC r' hr' b hb z'

lemma shl_density_leb_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ E : Set Phase, MeasurableSet E →
      vlasovMeasure lawD t E ≤ ENNReal.ofReal M * (volume : Measure Phase) E := by
  obtain ⟨M, hM0, hM⟩ := density_value_bound_of_baseProfile_law hbase
  refine ⟨M, hM0, fun t ht E hE => ?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ hE]
  calc ∫⁻ z in E, ENNReal.ofReal (lawD t z) ∂(volume : Measure Phase)
      ≤ ∫⁻ _z in E, ENNReal.ofReal M ∂(volume : Measure Phase) :=
        setLIntegral_mono' hE (fun z _ => ENNReal.ofReal_le_ofReal (hM t ht z))
    _ = ENNReal.ofReal M * (volume : Measure Phase) E := by rw [setLIntegral_const]

theorem shl_visit_bound2_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ s ∈ profileTimeInterval T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval T →
        ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
          vlasovMeasure lawD s {w : Phase |
              ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤
            ENNReal.ofReal (C * visitBound2 a b u) := by
  obtain ⟨L, hL0, hTaylor⟩ := trajectory_position_taylor_gen hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := shl_one_radius_bound_gen hbase hframe
  obtain ⟨M, hM0, hM⟩ := shl_density_leb_gen hbase
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set K : ℝ := C1 + M * (64 * V ^ 2) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK1 : ∀ p : ℝ, 0 ≤ p → C1 * p ≤ K * p := fun p hp =>
    mul_le_mul_of_nonneg_right (by rw [hKdef]; nlinarith [mul_nonneg hM0 (sq_nonneg V)]) hp
  set u₀ : ℝ := 1 / (L + 1) with hu₀def
  have hu₀pos : 0 < u₀ := by positivity
  have hu₀le : u₀ ≤ 1 := by
    rw [hu₀def, div_le_one (by linarith)]; linarith
  have hLu₀ : L * u₀ ^ 2 ≤ 1 := by
    rw [hu₀def, div_pow, one_pow, ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith
  refine ⟨K, hK0, u₀, hu₀pos, hu₀le, fun s hs u hu0 hu hsu a b ha hb ζ x₁ => ?_⟩
  have hLu : L * |s + u - s| ^ 2 ≤ 1 := by
    rw [add_sub_cancel_left, abs_of_nonneg hu0]
    have h1 : u ^ 2 ≤ u₀ ^ 2 := pow_le_pow_left₀ hu0 hu 2
    nlinarith
  
  have hfirst : vlasovMeasure lawD s {w : Phase | ‖position w - ζ‖ ≤ a} ≤
      ENNReal.ofReal (C1 * a ^ 3) := by
    have := hC1 s hs s hs ζ a ha
    simpa [hframe.characteristics.identity s hs] using this
  have hsub1 : {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ⊆
      {w : Phase | ‖position w - ζ‖ ≤ a} := fun w hw => hw.1
  have hsecond : vlasovMeasure lawD s {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (C1 * b ^ 3) := by
    refine le_trans (measure_mono ?_) (hC1 s hs (s + u) hsu x₁ b hb)
    intro w hw; exact hw.2
  have hbound1 : vlasovMeasure lawD s {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (K * a ^ 3) :=
    (measure_mono hsub1).trans hfirst |>.trans (ENNReal.ofReal_le_ofReal (hK1 _ (by positivity)))
  have hbound2 : vlasovMeasure lawD s {w : Phase |
      ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤
      ENNReal.ofReal (K * b ^ 3) :=
    hsecond.trans (ENNReal.ofReal_le_ofReal (hK1 _ (by positivity)))
  rcases eq_or_lt_of_le hu0 with hu00 | hupos
  · 
    subst hu00
    have hvb : visitBound2 a b 0 = min (a ^ 3) (b ^ 3) := by
      unfold visitBound2; simp
    rw [hvb]
    exact shl_le_min2 (by simpa [add_zero] using hbound1) (by simpa [add_zero] using hbound2)
  · 
    have hvb : visitBound2 a b u = min (a ^ 3) (min (b ^ 3) (a ^ 3 * b ^ 3 / u ^ 3)) := by
      unfold visitBound2; rw [if_neg hupos.ne']
    rw [hvb]
    have hEmeas : MeasurableSet {w : Phase |
        ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} := by
      have hc : Continuous (fun w : Phase => Φ (s + u) s w) :=
        flow_two_time_continuous_gen hframe hs hsu
      have h1 : Measurable (fun w : Phase => ‖position w - ζ‖) :=
        (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      have h2 : Measurable (fun w : Phase => ‖position (Φ (s + u) s w) - x₁‖) :=
        (continuous_norm.comp ((continuous_fst.comp hc).sub continuous_const)).measurable
      exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)
    have hleb := shl_leb_two_radius_gen hframe hL0 hTaylor hs hsu
      (by intro h; linarith [h, hupos]) hLu ha hb ζ x₁
    have hab : |s + u - s| = u := by rw [add_sub_cancel_left, abs_of_nonneg hu0]
    have hV : (volume : Measure Phase) {w : Phase |
        ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤
        ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3)) := by
      have h := hleb
      rw [hab] at h
      exact h
    have hthird : vlasovMeasure lawD s {w : Phase |
        ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤
        ENNReal.ofReal (K * (a ^ 3 * b ^ 3 / u ^ 3)) := by
      have ht : 0 ≤ a ^ 3 * b ^ 3 / u ^ 3 := by positivity
      have hX : 0 ≤ M * (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3)) := by positivity
      calc vlasovMeasure lawD s {w : Phase |
              ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b}
          ≤ ENNReal.ofReal M * (volume : Measure Phase) {w : Phase |
              ‖position w - ζ‖ ≤ a ∧ ‖position (Φ (s + u) s w) - x₁‖ ≤ b} :=
            hM s hs _ hEmeas
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3)) :=
            by gcongr
        _ = ENNReal.ofReal (M * (64 * V ^ 2 * (a ^ 3 * b ^ 3 / u ^ 3))) :=
            (ENNReal.ofReal_mul hM0).symm
        _ ≤ ENNReal.ofReal (K * (a ^ 3 * b ^ 3 / u ^ 3)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hKdef]
            nlinarith [mul_nonneg hC10 ht]
    exact shl_le_min3 hbound1 hbound2 hthird

end RieszChaos.ProofsB

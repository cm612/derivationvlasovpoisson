module

public import RieszChaos.ProofsB.S3.MixGoodFrame
public import RieszChaos.ProofsB.ShellVisits

/-!
# Short-time visit bounds for a general transported law

The visit probabilities along the characteristic flow of a flat profile are
controlled by the spatial density bound of the sampling law and by the
Liouville/Taylor expansion of the flow.  These are the law-separated
counterparts of `visit_bound_short_real`, specialized to a nonnegative
density `f` transported by the profile flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Real volume of the unit ball in `Pos`. -/
noncomputable def mixVolUnit : ℝ :=
  ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal

/-- Visit-set preimage identity under a law transported from time zero. -/
lemma mix_vlasov_visit_preimage {α T : ℝ} {g f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hpush : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    {r r' : ℝ} (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T)
    (a : ℝ) (z' : Phase) :
    vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} =
      vlasovMeasure f r {w : Phase |
        ‖position w - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' r w) - position (Φ r' 0 z')‖ ≤ a} := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hcont : Continuous (fun w : Phase => Φ r' r w) :=
    flow_two_time_continuous hframe hr hr'
  set B : Set Phase := {w : Phase |
      ‖position w - position (Φ r 0 z')‖ ≤ a ∧
      ‖position (Φ r' r w) - position (Φ r' 0 z')‖ ≤ a} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖position w - position (Φ r 0 z')‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
  have hmeas2 : Measurable (fun w : Phase =>
      ‖position (Φ r' r w) - position (Φ r' 0 z')‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hpre : {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
        ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} = (Φ r 0) ⁻¹' B := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, hB]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [hframe.characteristics.composition r' hr' r hr 0 h0 z]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← hframe.characteristics.composition r' hr' r hr 0 h0 z]
      exact h2
  rw [hpre]
  exact (hpush r hr).measure_preimage hBmeas.nullMeasurableSet

/-- One-time spatial mass bound `O(a^3)` for a transported law. -/
lemma mix_visit_bound_one_time {α T : ℝ} {g f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hpush : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z)
    (hmeasF : ∀ t ∈ profileTimeInterval T, Measurable (f t))
    (hslice : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos))
    (R : ℝ) (hR0 : 0 ≤ R)
    (hspatial : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R) :
    ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      vlasovMeasure f 0 {z : Phase |
          ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} ≤
        ENNReal.ofReal ((R * mixVolUnit) * a ^ 3) := by
  intro r hr a ha z'
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := mixVolUnit with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hV, mixVolUnit]
    exact ENNReal.ofReal_toReal (measure_ball_lt_top.ne)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  set x₀ : Pos := position (Φ r 0 z') with hx₀
  set A : Set Phase := {w : Phase | ‖position w - x₀‖ ≤ a} with hA
  have hAmeas : MeasurableSet A :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
      measurableSet_Iic)
  have hpushr : vlasovMeasure f 0 {z : Phase |
        ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} = vlasovMeasure f r A := by
    have hpre : {z : Phase | ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} =
        (Φ r 0) ⁻¹' A := by
      ext z; simp [A, x₀]
    rw [hpre]
    exact (hpush r hr).measure_preimage hAmeas.nullMeasurableSet
  rw [hpushr]
  have hfmeas : Measurable (fun w : Phase => ENNReal.ofReal (f r w)) :=
    (hmeasF r hr).ennreal_ofReal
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
      rw [← ofReal_integral_eq_lintegral_ofReal (hslice r hr x)
        (Filter.Eventually.of_forall fun v => hnonneg r hr (x, v))]
      have hnonneg_rho : 0 ≤ spatialDensity f r x :=
        integral_nonneg fun v => hnonneg r hr (x, v)
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_abs := (le_abs_self (spatialDensity f r x)).trans (hspatial r hr x)
      exact hle_abs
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
  have hcalc : vlasovMeasure f r A ≤ ENNReal.ofReal ((R * V) * a ^ 3) := by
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
  simpa [hV] using hcalc

/-- Short-time Taylor expansion of the flow at fixed field Lipschitz bound. -/
lemma mix_trajectory_position_taylor {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ t ∈ profileTimeInterval T, ∀ x₁ x₂ : Pos,
      ‖rieszField α g t x₁ - rieszField α g t x₂‖ ≤ L * ‖x₁ - x₂‖) :
    ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      L * |r' - r| ^ 2 ≤ 1 →
      ∀ x v₁ v₂ : Pos,
        ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
            (r' - r) • (v₁ - v₂)‖ ≤
          (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  intro r hr r' hr' hLr x v₁ v₂
  rcases le_total r r' with hrr | hrr
  · have habs : |r' - r| = r' - r := abs_of_nonneg (sub_nonneg.mpr hrr)
    have h := trajectory_position_taylor_forward_aux (f := g) hframe L hL0 hLip
      hr hr' hrr x v₁ v₂ (by simpa [habs] using hLr)
    simpa [habs] using h
  · have habs : |r' - r| = r - r' := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrr)]; ring
    have h := trajectory_position_taylor_backward_aux (f := g) hframe L hL0 hLip
      hr hr' hrr x v₁ v₂ (by simpa [habs] using hLr)
    simpa [habs] using h

set_option maxHeartbeats 600000 in
/-- Short-time two-time visit bound `O(a^6 / |r-r'|^3)` for a transported
law, from its bounded phase density. -/
lemma mix_visit_bound_ratio_of_taylor {α T : ℝ} {g f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hpush : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (M : ℝ) (hM0 : 0 ≤ M)
    (hphase : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z ≤ M)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
        vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
            ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
          ENNReal.ofReal ((M * (64 * mixVolUnit ^ 2)) * (a ^ 6 / |r' - r| ^ 3)) := by
  intro r hr r' hr' hrr hLs a ha ha1 z'
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set V : ℝ := mixVolUnit with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  rw [mix_vlasov_visit_preimage hframe hpush hr hr' a z']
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
  have hmeas2 : Measurable (fun w : Phase =>
      ‖position (Φ r' r w) - x₁‖) :=
    (continuous_norm.comp ((continuous_fst.comp hcont).sub continuous_const)).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvol := volume_visit_set_le (hframe := hframe) (L := L) hL0 hTaylor
    hr hr' hrr hLs ha z'
  have hvol' : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) := by
    simpa only [B, hB, x₀, x₁, V, mixVolUnit] using hvol
  calc vlasovMeasure f r B
      = ∫⁻ w in B, ENNReal.ofReal (f r w) ∂(volume : Measure Phase) := by
        rw [vlasovMeasure, withDensity_apply _ hBmeas]
    _ ≤ ∫⁻ w in B, ENNReal.ofReal M ∂(volume : Measure Phase) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hphase r hr w)
    _ = ENNReal.ofReal M * (volume : Measure Phase) B := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (64 * V ^ 2 * (a ^ 6 / |r' - r| ^ 3)) :=
        mul_le_mul_of_nonneg_left hvol' zero_le
    _ = ENNReal.ofReal ((M * (64 * mixVolUnit ^ 2)) * (a ^ 6 / |r' - r| ^ 3)) := by
        rw [← ENNReal.ofReal_mul hM0]
        congr 1
        simp only [hV]
        ring

set_option maxHeartbeats 700000 in
/-- Short-time visit estimate in the `visitBound` form for a transported law. -/
lemma mix_visit_bound_short {α T : ℝ} {g f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hpush : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z)
    (hmeasF : ∀ t ∈ profileTimeInterval T, Measurable (f t))
    (hslice : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos))
    (R : ℝ) (hR0 : 0 ≤ R)
    (hspatial : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hphase : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z ≤ M)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      |r' - r| ≤ (L + 1)⁻¹ →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
        vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
            ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
          ENNReal.ofReal ((max (R * mixVolUnit)
            (M * (64 * mixVolUnit ^ 2))) * visitBound a |r' - r|) := by
  let C1 : ℝ := R * mixVolUnit
  let C2 : ℝ := M * (64 * mixVolUnit ^ 2)
  let C : ℝ := max C1 C2
  have hC10 : 0 ≤ C1 := by
    dsimp [C1]
    exact mul_nonneg hR0 ENNReal.toReal_nonneg
  have hC20 : 0 ≤ C2 := by
    dsimp [C2]
    exact mul_nonneg hM0 (by positivity)
  have hC0 : 0 ≤ C := le_trans hC10 (le_max_left _ _)
  have hC1le : C1 ≤ C := le_max_left _ _
  have hC2le : C2 ≤ C := le_max_right _ _
  have hC1 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      vlasovMeasure f 0 {z : Phase |
          ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a} ≤
        ENNReal.ofReal (C1 * a ^ 3) := by
    simpa [C1] using
      mix_visit_bound_one_time hframe hpush hnonneg hmeasF hslice R hR0 hspatial
  have hC2 : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
        vlasovMeasure f 0 {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
            ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
          ENNReal.ofReal (C2 * (a ^ 6 / |r' - r| ^ 3)) := by
    simpa [C2] using
      mix_visit_bound_ratio_of_taylor hframe hpush M hM0 hphase hL0 hTaylor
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
    rw [show max (R * mixVolUnit) (M * (64 * mixVolUnit ^ 2)) = C by rfl]
    rw [mul_min_of_nonneg _ _ hC0]
    rw [ENNReal.ofReal_min]
    exact le_min hcube hratio

/-- Real-valued version of the short-time visit estimate, with explicit
uniform constants in `R, M, L`. -/
lemma mix_visit_bound_short_real {α T : ℝ} {g f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hpush : ∀ t ∈ profileTimeInterval T,
      MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z)
    (hmeasF : ∀ t ∈ profileTimeInterval T, Measurable (f t))
    (hslice : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos))
    (R : ℝ) (hR0 : 0 ≤ R)
    (hspatial : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hphase : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z ≤ M)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      |r' - r| ≤ (L + 1)⁻¹ →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
        (vlasovMeasure f 0).real {z : Phase |
            ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ a ∧
            ‖position (Φ r' 0 z) - position (Φ r' 0 z')‖ ≤ a} ≤
          (max (R * mixVolUnit) (M * (64 * mixVolUnit ^ 2))) *
            visitBound a |r' - r| := by
  intro r hr r' hr' hsmall a ha ha1 z'
  have hC0 : 0 ≤ max (R * mixVolUnit) (M * (64 * mixVolUnit ^ 2)) := by
    apply le_trans (mul_nonneg hR0 ENNReal.toReal_nonneg)
    exact le_max_left _ _
  exact measure_real_le_of_le_ofReal
    (mul_nonneg hC0 (visitBound_nonneg ha.le (abs_nonneg _)))
    (mix_visit_bound_short hframe hpush hnonneg hmeasF hslice R hR0 hspatial
      M hM0 hphase hL0 hTaylor r hr r' hr' hsmall a ha ha1 z')

end RieszChaos.ProofsB

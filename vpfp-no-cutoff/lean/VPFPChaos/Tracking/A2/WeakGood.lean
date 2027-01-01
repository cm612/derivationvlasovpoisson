module

public import VPFPChaos.Tracking.A2.CZAlgebra
public import VPFPChaos.Tracking.A2.KernelTail
public import VPFPChaos.Tracking.A2.L1Operator

/-!
# A2: estimates for the good and bad parts of the dyadic Calderón–Zygmund decomposition

We record the elementary integrability facts for bounded fields supported in a finite box,
the measure and integral bounds for the union of maximal good cubes, and the `L²` bound
for the good part `g`, with the bad-tail term isolated so that it can be sent to zero.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The boxes `[-M, M)^3` are monotone in `M`. -/
lemma trkA2_box_subset_of_le {M M' : ℕ} (h : M ≤ M') :
    trkA2_box M ⊆ trkA2_box M' := by
  intro x hx i
  have hi := hx i
  have hMR : (M : ℝ) ≤ (M' : ℝ) := Nat.cast_le.mpr h
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Every dyadic cube is contained in the outer box (re-exported for convenience). -/
lemma trkA2_goodUnion_subset_box {M N : ℕ} (hM : 0 < M) (lam : ℝ) (Q : Pos → Pos) :
    trkA2_goodUnion N M lam Q ⊆ trkA2_box M := by
  intro z hz
  rcases Set.mem_iUnion₂.mp hz with ⟨c, _, hzc⟩
  exact trkA2_Cube_subset_box hM c hzc

/-- The union of maximal good cubes has finite measure. -/
lemma trkA2_goodUnion_volume_ne_top {M N : ℕ} (hM : 0 < M) (lam : ℝ) (Q : Pos → Pos) :
    volume (trkA2_goodUnion N M lam Q) ≠ ⊤ := by
  have hsub := trkA2_goodUnion_subset_box (N := N) hM lam Q
  exact ne_top_of_le_ne_top (trkA2_box_volume_ne_top hM) (measure_mono hsub)

/-- A measurable field bounded by `B` and supported in a box is integrable. -/
lemma trkA2_integrable_of_bounded_box {M : ℕ} (hM : 0 < M) {Q : Pos → Pos} {B : ℝ}
    (hQm : Measurable Q) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0) :
    Integrable Q (volume : Measure Pos) := by
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  have hboxtop : volume (trkA2_box M) ≠ ⊤ := trkA2_box_volume_ne_top hM
  have hind : Integrable ((trkA2_box M).indicator fun _ : Pos => (1 : ℝ))
      (volume : Measure Pos) :=
    (integrable_indicator_iff (trkA2_box_measurable M)).mpr
      (integrableOn_const hboxtop (by simp))
  have hmaj : Integrable
      (fun z : Pos => B * (trkA2_box M).indicator (fun _ : Pos => (1 : ℝ)) z)
      (volume : Measure Pos) := hind.const_mul B
  refine hmaj.mono' hQm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ trkA2_box M
  · rw [Set.indicator_of_mem hz, mul_one]
    exact hQbdd z
  · rw [hQbox z hz, norm_zero, Set.indicator_of_notMem hz, mul_zero]

/-- A measurable field bounded by `B` and supported in a box has integrable squared norm. -/
lemma trkA2_integrable_norm_sq_of_bounded_box {M : ℕ} (hM : 0 < M) {Q : Pos → Pos} {B : ℝ}
    (hQm : Measurable Q) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0) :
    Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos) := by
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  have hboxtop : volume (trkA2_box M) ≠ ⊤ := trkA2_box_volume_ne_top hM
  have hind : Integrable ((trkA2_box M).indicator fun _ : Pos => (1 : ℝ))
      (volume : Measure Pos) :=
    (integrable_indicator_iff (trkA2_box_measurable M)).mpr
      (integrableOn_const hboxtop (by simp))
  have hmaj : Integrable
      (fun z : Pos => B ^ 2 * (trkA2_box M).indicator (fun _ : Pos => (1 : ℝ)) z)
      (volume : Measure Pos) := hind.const_mul (B ^ 2)
  refine hmaj.mono' ((hQm.norm.pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hz : z ∈ trkA2_box M
  · rw [Set.indicator_of_mem hz, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQbdd z) 2
  · rw [hQbox z hz, norm_zero, zero_pow two_ne_zero, Set.indicator_of_notMem hz, mul_zero]

/-- The sum of the bad fields complements the good field to `Q`. -/
lemma trkA2_gField_add_sum_bField {M N : ℕ} {lam : ℝ} {Q : Pos → Pos} (z : Pos) :
    trkA2_gField (N := N) M lam Q z +
      ∑ c ∈ trkA2_maxGoodFinset (N := N) M lam Q, trkA2_bField M lam Q c z = Q z := by
  unfold trkA2_gField
  abel

/-- The measure of the union of maximal good cubes is controlled by the superlevel
integral of `Q`. -/
lemma trkA2_goodUnion_volume_real_le {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} (hQint : Integrable Q (volume : Measure Pos)) :
    lam * volume.real (trkA2_goodUnion N M lam Q) ≤
      ∫ z in trkA2_goodUnion N M lam Q, ‖Q z‖ := by
  classical
  set S := trkA2_maxGoodFinset (N := N) M lam Q with hS
  have hpair : Set.PairwiseDisjoint (↑S : Set (trkA2_Cube N)) (fun c => c.set M) :=
    trkA2_maxGood_pairwiseDisjoint hM N lam Q
  have hmeas : ∀ c ∈ S, MeasurableSet (c.set M) := fun c _ => trkA2_Cube_measurable M c
  have hfin : ∀ c ∈ S, volume (c.set M) ≠ ⊤ := by
    intro c _
    rw [show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl, trkA2_dyadicCube_volume hM]
    exact ENNReal.ofReal_ne_top
  have hvol : volume.real (trkA2_goodUnion N M lam Q) = ∑ c ∈ S, volume.real (c.set M) := by
    unfold trkA2_goodUnion
    exact measureReal_biUnion_finset hpair hmeas hfin
  have hint : (∫ z in trkA2_goodUnion N M lam Q, ‖Q z‖) =
      ∑ c ∈ S, ∫ z in c.set M, ‖Q z‖ := by
    unfold trkA2_goodUnion
    refine integral_biUnion_finset S ?_ ?_ ?_
    · exact hmeas
    · intro c hc d hd hne
      exact trkA2_maxGood_disjoint hM (trkA2_mem_maxGoodFinset.mp hc)
        (trkA2_mem_maxGoodFinset.mp hd) hne
    · intro c _
      exact hQint.norm.integrableOn
  rw [hvol, hint, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hcgood := (trkA2_mem_maxGoodFinset.mp hc).1
  have hgood : lam * (trkA2_cubeSide M c.level) ^ 3 <
      ∫ z in c.set M, ‖Q z‖ := by
    simpa [trkA2_CubeGood, trkA2_Good, trkA2_Cube.set, trkA2_Cube.level] using hcgood
  have hcvol : volume.real (c.set M) = (trkA2_cubeSide M c.level) ^ 3 := by
    rw [Measure.real_def]
    exact trkA2_Cube_volume_toReal hM c
  rw [hcvol]
  exact le_of_lt hgood

/-- The real volume of the union of maximal good cubes is at most `‖Q‖₁ / λ`. -/
lemma trkA2_goodUnion_volume_real_le_div {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} (hQint : Integrable Q (volume : Measure Pos)) :
    volume.real (trkA2_goodUnion N M lam Q) ≤ (∫ z : Pos, ‖Q z‖) / lam := by
  have h1 := trkA2_goodUnion_volume_real_le (N := N) hM hlam hQint
  have h2 : (∫ z in trkA2_goodUnion N M lam Q, ‖Q z‖) ≤ ∫ z : Pos, ‖Q z‖ :=
    setIntegral_le_integral hQint.norm (Filter.Eventually.of_forall fun z => norm_nonneg _)
  have h3 : lam * volume.real (trkA2_goodUnion N M lam Q) ≤ ∫ z : Pos, ‖Q z‖ :=
    h1.trans h2
  rw [le_div_iff₀ hlam]
  linarith [h3]

/-- The `ENNReal` form of the good-union volume bound. -/
lemma trkA2_goodUnion_volume_lintegral_le {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} (hQint : Integrable Q (volume : Measure Pos)) :
    ENNReal.ofReal lam * volume (trkA2_goodUnion N M lam Q) ≤
      ∫⁻ z in trkA2_goodUnion N M lam Q, ENNReal.ofReal ‖Q z‖ := by
  have hreal := trkA2_goodUnion_volume_real_le (N := N) hM hlam hQint
  have hUtop := trkA2_goodUnion_volume_ne_top (N := N) hM lam Q
  have hconvL : ∫⁻ z in trkA2_goodUnion N M lam Q, ENNReal.ofReal ‖Q z‖ =
      ENNReal.ofReal (∫ z in trkA2_goodUnion N M lam Q, ‖Q z‖) :=
    (ofReal_integral_eq_lintegral_ofReal hQint.norm.integrableOn
      (Filter.Eventually.of_forall fun z => norm_nonneg _)).symm
  rw [hconvL, ← ENNReal.ofReal_toReal hUtop, ← Measure.real_def,
    ← ENNReal.ofReal_mul hlam.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- On the bad tail set, `‖Q‖² ≤ B ‖Q‖`, hence the tail squared integral is dominated by
`B` times the bad tail integral. -/
lemma trkA2_badTail_integral_sq_le {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} {B : ℝ} (hQm : Measurable Q) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0) :
    ∫ z in trkA2_badTailSet N M lam Q, ‖Q z‖ ^ 2 ≤
      B * trkA2_badTail N M lam Q := by
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  have hQint := trkA2_integrable_of_bounded_box hM hQm hQbdd hQbox
  have hQ2 := trkA2_integrable_norm_sq_of_bounded_box hM hQm hQbdd hQbox
  have hSmeas := trkA2_badTailSet_measurable (N := N) (M := M) (lam := lam) (Q := Q) hQm
  have hmono : (∫ z in trkA2_badTailSet N M lam Q, ‖Q z‖ ^ 2) ≤
      ∫ z in trkA2_badTailSet N M lam Q, B * ‖Q z‖ := by
    refine setIntegral_mono_on hQ2.integrableOn (hQint.norm.const_mul B).integrableOn
      hSmeas ?_
    intro z _
    calc ‖Q z‖ ^ 2 = ‖Q z‖ * ‖Q z‖ := sq _
      _ ≤ B * ‖Q z‖ := mul_le_mul_of_nonneg_right (hQbdd z) (norm_nonneg _)
  rw [integral_const_mul] at hmono
  exact hmono

/-- **Good-part `L²` bound for the dyadic CZ decomposition.** On the union of maximal good
cubes `‖g‖ ≤ 8λ`; outside it `g = Q` and the exceptional part contributes only the bad tail.
The constant `65` is `64 + 1`. -/
lemma trkA2_gField_sq_integral_le {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} {B : ℝ} (hQm : Measurable Q) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQint : Integrable Q (volume : Measure Pos))
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0)
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3) :
    ∫ z : Pos, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2 ≤
      65 * lam * (∫ z : Pos, ‖Q z‖) + B * trkA2_badTail N M lam Q := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  set U := trkA2_goodUnion N M lam Q with hUdef
  have hUmeas : MeasurableSet U := trkA2_goodUnion_measurable N M lam Q
  have hUtop : volume U ≠ ⊤ := trkA2_goodUnion_volume_ne_top (N := N) hM lam Q
  have hg2 : Integrable (fun z : Pos => ‖trkA2_gField (N := N) M lam Q z‖ ^ 2)
      (volume : Measure Pos) :=
    trkA2_gField_sq_integrable (N := N) hM hlam hQm hQbdd hQint hQbox hTop
  have hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_integrable_norm_sq_of_bounded_box hM hQm hQbdd hQbox
  have hUvol : lam * volume.real U ≤ ∫ z in U, ‖Q z‖ :=
    trkA2_goodUnion_volume_real_le (N := N) hM hlam hQint
  have hUint_le : (∫ z in U, ‖Q z‖) ≤ ∫ z : Pos, ‖Q z‖ :=
    setIntegral_le_integral hQint.norm (Filter.Eventually.of_forall fun z => norm_nonneg _)
  -- integral over `U`
  have hIntU : (∫ z in U, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2) ≤
      64 * lam * (∫ z : Pos, ‖Q z‖) := by
    have hmonoU : (∫ z in U, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2) ≤
        ∫ z in U, (8 * lam) ^ 2 := by
      refine setIntegral_mono_on hg2.integrableOn (integrableOn_const hUtop (by finiteness))
        hUmeas ?_
      intro z hz
      have hle := trkA2_gField_norm_le_eight_on_U (N := N) hM hQint hTop hz
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hconstU : (∫ z in U, (8 * lam) ^ 2) = (8 * lam) ^ 2 * volume.real U := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    have hvolstep : (8 * lam) ^ 2 * volume.real U ≤
        64 * lam * (∫ z in U, ‖Q z‖) := by
      calc (8 * lam) ^ 2 * volume.real U
          = (64 * lam) * (lam * volume.real U) := by ring
        _ ≤ (64 * lam) * (∫ z in U, ‖Q z‖) :=
            mul_le_mul_of_nonneg_left hUvol (by positivity)
    calc (∫ z in U, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2)
        ≤ (8 * lam) ^ 2 * volume.real U := by
          simpa [hconstU] using hmonoU
      _ ≤ 64 * lam * (∫ z in U, ‖Q z‖) := hvolstep
      _ ≤ 64 * lam * (∫ z : Pos, ‖Q z‖) :=
          mul_le_mul_of_nonneg_left hUint_le (by positivity)
  -- integral over `Uᶜ`
  have hIntUc : (∫ z in Uᶜ, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2) ≤
      lam * (∫ z : Pos, ‖Q z‖) + B * trkA2_badTail N M lam Q := by
    have hcongr : (∫ z in Uᶜ, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2) =
        ∫ z in Uᶜ, ‖Q z‖ ^ 2 := by
      refine setIntegral_congr_fun hUmeas.compl ?_
      intro z hz
      dsimp only
      rw [trkA2_gField_eq_Q_of_notMem (N := N) (M := M) (lam := lam) (Q := Q) hz]
    rw [hcongr]
    -- split `Uᶜ` into `‖Q‖ ≤ λ` and `λ < ‖Q‖`
    set A0 : Set Pos := {z : Pos | ‖Q z‖ ≤ lam} with hA0def
    have hA0meas : MeasurableSet A0 :=
      measurableSet_le (continuous_norm.measurable.comp hQm) measurable_const
    have hsplit : (∫ z in Uᶜ, ‖Q z‖ ^ 2) =
        (∫ z in Uᶜ ∩ A0, ‖Q z‖ ^ 2) + ∫ z in Uᶜ \ A0, ‖Q z‖ ^ 2 := by
      have h := integral_inter_add_sdiff (μ := (volume : Measure Pos))
        (f := fun z : Pos => ‖Q z‖ ^ 2) (s := Uᶜ) (t := A0) hA0meas hQ2.integrableOn
      exact h.symm
    have hlow : (∫ z in Uᶜ ∩ A0, ‖Q z‖ ^ 2) ≤ lam * (∫ z : Pos, ‖Q z‖) := by
      have hmono : (∫ z in Uᶜ ∩ A0, ‖Q z‖ ^ 2) ≤
          ∫ z in Uᶜ ∩ A0, lam * ‖Q z‖ := by
        refine setIntegral_mono_on hQ2.integrableOn (hQint.norm.const_mul lam).integrableOn
          (hUmeas.compl.inter hA0meas) ?_
        intro z hz
        have hzle : ‖Q z‖ ≤ lam := hz.2
        calc ‖Q z‖ ^ 2 = ‖Q z‖ * ‖Q z‖ := sq _
          _ ≤ lam * ‖Q z‖ := mul_le_mul_of_nonneg_right hzle (norm_nonneg _)
      rw [integral_const_mul] at hmono
      have hsetle : (∫ z in Uᶜ ∩ A0, ‖Q z‖) ≤ ∫ z : Pos, ‖Q z‖ :=
        setIntegral_le_integral hQint.norm (Filter.Eventually.of_forall fun z => norm_nonneg _)
      exact hmono.trans (mul_le_mul_of_nonneg_left hsetle hlam.le)
    have hhigh : (∫ z in Uᶜ \ A0, ‖Q z‖ ^ 2) ≤ B * trkA2_badTail N M lam Q := by
      have hsetEq : (Uᶜ \ A0) = trkA2_badTailSet N M lam Q := by
        ext z
        constructor
        · intro hz
          have hzU : z ∉ U := hz.1
          have hznotle : ¬ ‖Q z‖ ≤ lam := hz.2
          have hzlt : lam < ‖Q z‖ := lt_of_not_ge hznotle
          have hzbox : z ∈ trkA2_box M := by
            by_contra hnot
            have hQzero : Q z = 0 := hQbox z hnot
            rw [hQzero, norm_zero] at hzlt
            linarith
          exact ⟨hzbox, hzU, hzlt⟩
        · intro hz
          rcases hz with ⟨_, hzU, hzlt⟩
          refine ⟨hzU, ?_⟩
          exact not_le.mpr hzlt
      rw [hsetEq]
      exact trkA2_badTail_integral_sq_le (N := N) hM hlam hQm hQbdd hQbox
    calc (∫ z in Uᶜ, ‖Q z‖ ^ 2)
        = (∫ z in Uᶜ ∩ A0, ‖Q z‖ ^ 2) + ∫ z in Uᶜ \ A0, ‖Q z‖ ^ 2 := hsplit
      _ ≤ lam * (∫ z : Pos, ‖Q z‖) + B * trkA2_badTail N M lam Q :=
          add_le_add hlow hhigh
  -- combine the two parts
  have hcompl := integral_add_compl hUmeas hg2
  calc ∫ z : Pos, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2
      = (∫ z in U, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2) +
          ∫ z in Uᶜ, ‖trkA2_gField (N := N) M lam Q z‖ ^ 2 := hcompl.symm
    _ ≤ 64 * lam * (∫ z : Pos, ‖Q z‖) +
          (lam * (∫ z : Pos, ‖Q z‖) + B * trkA2_badTail N M lam Q) :=
        add_le_add hIntU hIntUc
    _ = 65 * lam * (∫ z : Pos, ‖Q z‖) + B * trkA2_badTail N M lam Q := by ring

end VPFPChaos.Tracking.A2

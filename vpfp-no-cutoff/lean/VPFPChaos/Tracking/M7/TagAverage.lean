module

public import VPFPChaos.Tracking.M7.SingleTag
public import VPFPChaos.Tracking.M7.Fubini

/-!
# Block L (m7): integrating the single-tag bound over centres and tags

The single-tag bound is integrated over the centre `x` in the mass-`1/2` cube using
Tonelli, and then symmetrised over the `N` particle labels.  The result is a lower bound
of order `δ³` for the probability that a positive fraction of labels have a large tagged
force error.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open VPFPChaos.Tracking.X2
open scoped NNReal ENNReal

/-- The single-tag event in the product `Pos × (Fin (n+1) → Pos)`. -/
def trkM7_tagProdSet {n : ℕ} (R r t : ℝ) (E0 : Pos → Pos) :
    Set (Pos × (Fin (n + 1) → Pos)) :=
  {p | p.1 ∈ trkL_cube R ∧
    (∃! j : Fin (n + 1), p.2 j ∈ Metric.closedBall p.1 r \ {p.1}) ∧
    t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
      (∑ k : Fin (n + 1), kC (p.1 - p.2 k)) - E0 p.1‖}

/-- The tag-`0` event on configurations of `n + 2` positions. -/
def trkM7_tag0Set {n : ℕ} (R r t : ℝ) (E0 : Pos → Pos) : Set (Fin (n + 2) → Pos) :=
  {c | c 0 ∈ trkL_cube R ∧
    (∃! j : Fin (n + 1), c j.succ ∈ Metric.closedBall (c 0) r \ {c 0}) ∧
    t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
      (∑ k : Fin (n + 1), kC (c 0 - c k.succ)) - E0 (c 0)‖}

/-- The single-tag event at a fixed centre `x` on `n + 1` other particles. -/
def trkM7_singleEvent {n : ℕ} (x : Pos) (r t : ℝ) (E0 : Pos → Pos) :
    Set (Fin (n + 1) → Pos) :=
  {f | (∃! j : Fin (n + 1), f j ∈ Metric.closedBall x r \ {x}) ∧
    t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
      (∑ k : Fin (n + 1), kC (x - f k)) - E0 x‖}

/-- The tag-zero event is a preimage of the unique-close-neighbour event. -/
lemma trkM7_tag0Set_eq_preimage {n : ℕ} (R r t : ℝ) (E0 : Pos → Pos) :
    trkM7_tag0Set (n := n) R r t E0
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Pos) 0) ⁻¹'
          trkM7_tagProdSet (n := n) R r t E0 := by
  ext c
  have hsplit := trkM7_split0_apply (n := n + 1) c
  simp only [Set.mem_preimage, trkM7_tag0Set, trkM7_tagProdSet, hsplit]
  tauto

/-- Joint measurability of the single-tag product event. -/
lemma trkM7_tagProdSet_measurable {n : ℕ} {R r t : ℝ} {E0 : Pos → Pos}
    (hE0 : Measurable E0) :
    MeasurableSet (trkM7_tagProdSet (n := n) R r t E0) := by
  classical
  -- the centre-in-cube condition
  have hA : MeasurableSet {p : Pos × (Fin (n + 1) → Pos) | p.1 ∈ trkL_cube R} :=
    (trkL_cube_measurable R).preimage continuous_fst.measurable
  -- the conditions `p.2 j ∈ closedBall p.1 r \ {p.1}`
  have hB : ∀ j : Fin (n + 1), MeasurableSet
      {p : Pos × (Fin (n + 1) → Pos) | p.2 j ∈ Metric.closedBall p.1 r \ {p.1}} := by
    intro j
    have hcont : Continuous fun p : Pos × (Fin (n + 1) → Pos) => p.2 j - p.1 := by
      have h1 : Continuous fun p : Pos × (Fin (n + 1) → Pos) => p.2 j :=
        (continuous_apply j).comp continuous_snd
      exact h1.sub continuous_fst
    have hclosed : IsClosed {p : Pos × (Fin (n + 1) → Pos) | p.2 j ∈ Metric.closedBall p.1 r} := by
      have hset : {p : Pos × (Fin (n + 1) → Pos) | p.2 j ∈ Metric.closedBall p.1 r}
          = (fun p : Pos × (Fin (n + 1) → Pos) => p.2 j - p.1) ⁻¹'
              Metric.closedBall (0 : Pos) r := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
          sub_zero, norm_sub_rev]
      rw [hset]
      exact (Metric.isClosed_closedBall (x := (0 : Pos)) (ε := r)).preimage hcont
    have hopen : IsClosed {p : Pos × (Fin (n + 1) → Pos) | p.2 j = p.1} := by
      have hset : {p : Pos × (Fin (n + 1) → Pos) | p.2 j = p.1}
          = (fun p : Pos × (Fin (n + 1) → Pos) => p.2 j - p.1) ⁻¹' {0} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
      rw [hset]
      exact isClosed_singleton.preimage hcont
    have hset : {p : Pos × (Fin (n + 1) → Pos) | p.2 j ∈ Metric.closedBall p.1 r \ {p.1}}
        = {p | p.2 j ∈ Metric.closedBall p.1 r} \ {p | p.2 j = p.1} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [hset]
    exact hclosed.measurableSet.diff hopen.measurableSet
  -- the unique-close-neighbour condition
  have hUniq : MeasurableSet {p : Pos × (Fin (n + 1) → Pos) |
      ∃! j : Fin (n + 1), p.2 j ∈ Metric.closedBall p.1 r \ {p.1}} := by
    have hset : {p : Pos × (Fin (n + 1) → Pos) |
        ∃! j : Fin (n + 1), p.2 j ∈ Metric.closedBall p.1 r \ {p.1}}
        = ⋃ j : Fin (n + 1), ({p | p.2 j ∈ Metric.closedBall p.1 r \ {p.1}} ∩
            ⋂ k ∈ Finset.univ.erase j,
              {p | p.2 k ∈ Metric.closedBall p.1 r \ {p.1}}ᶜ) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_erase, exists_prop]
      constructor
      · rintro ⟨j, hj, huniq⟩
        refine ⟨j, hj, ?_⟩
        rintro k ⟨hkj, _⟩ hk
        exact hkj (huniq k hk)
      · rintro ⟨j, hj, hall⟩
        refine ⟨j, hj, ?_⟩
        intro k hk
        by_contra hkj
        exact hall k ⟨hkj, Finset.mem_univ k⟩ hk
    rw [hset]
    refine MeasurableSet.iUnion fun j => ?_
    refine (hB j).inter ?_
    refine MeasurableSet.biInter (Finset.univ.erase j).countable_toSet fun k _ => ?_
    exact (hB k).compl
  -- the tagged error condition
  have hErr : MeasurableSet {p : Pos × (Fin (n + 1) → Pos) |
      t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
        (∑ k : Fin (n + 1), kC (p.1 - p.2 k)) - E0 p.1‖} := by
    have hkmeas : ∀ k : Fin (n + 1),
        Measurable fun p : Pos × (Fin (n + 1) → Pos) => kC (p.1 - p.2 k) := by
      intro k
      have hdiff : Measurable fun p : Pos × (Fin (n + 1) → Pos) => p.1 - p.2 k :=
        continuous_fst.measurable.sub ((continuous_apply k).comp continuous_snd).measurable
      exact trkL_kC_measurable.comp hdiff
    have hsum : Measurable fun p : Pos × (Fin (n + 1) → Pos) =>
        ∑ k : Fin (n + 1), kC (p.1 - p.2 k) :=
      Finset.measurable_sum _ fun k _ => hkmeas k
    have hsm : Measurable fun p : Pos × (Fin (n + 1) → Pos) =>
        (((n + 2 : ℕ) : ℝ)⁻¹) • (∑ k : Fin (n + 1), kC (p.1 - p.2 k)) :=
      hsum.const_smul (((n + 2 : ℕ) : ℝ)⁻¹)
    have hEsub : Measurable fun p : Pos × (Fin (n + 1) → Pos) => E0 p.1 :=
      hE0.comp measurable_fst
    have hfun : Measurable fun p : Pos × (Fin (n + 1) → Pos) =>
        (((n + 2 : ℕ) : ℝ)⁻¹) • (∑ k : Fin (n + 1), kC (p.1 - p.2 k)) - E0 p.1 := by
      have h := hsm.sub hEsub
      convert h using 1
    exact (isClosed_le continuous_const continuous_norm).measurableSet.preimage hfun
  have hset : trkM7_tagProdSet (n := n) R r t E0
      = {p : Pos × (Fin (n + 1) → Pos) | p.1 ∈ trkL_cube R} ∩
        {p : Pos × (Fin (n + 1) → Pos) |
          ∃! j : Fin (n + 1), p.2 j ∈ Metric.closedBall p.1 r \ {p.1}} ∩
        {p : Pos × (Fin (n + 1) → Pos) |
          t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
            (∑ k : Fin (n + 1), kC (p.1 - p.2 k)) - E0 p.1‖} := by
    ext p
    simp only [trkM7_tagProdSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hset]
  exact (hA.inter hUniq).inter hErr

/-- Measurability of the single-tag event at a fixed centre. -/
lemma trkM7_singleEvent_measurable {n : ℕ} {x : Pos} {r t : ℝ} {E0 : Pos → Pos}
    (hE0 : Measurable E0) :
    MeasurableSet (trkM7_singleEvent (n := n) x r t E0) := by
  classical
  have hB : ∀ j : Fin (n + 1),
      MeasurableSet {f : Fin (n + 1) → Pos | f j ∈ Metric.closedBall x r \ {x}} := by
    intro j
    have hcont : Continuous fun f : Fin (n + 1) → Pos => f j - x :=
      (continuous_apply j).sub continuous_const
    have hclosed : IsClosed {f : Fin (n + 1) → Pos | f j ∈ Metric.closedBall x r} := by
      have hset : {f : Fin (n + 1) → Pos | f j ∈ Metric.closedBall x r}
          = (fun f : Fin (n + 1) → Pos => f j - x) ⁻¹' Metric.closedBall (0 : Pos) r := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
          sub_zero, norm_sub_rev]
      rw [hset]
      exact (Metric.isClosed_closedBall (x := (0 : Pos)) (ε := r)).preimage hcont
    have hpt : IsClosed {f : Fin (n + 1) → Pos | f j = x} := by
      have hset : {f : Fin (n + 1) → Pos | f j = x}
          = (fun f : Fin (n + 1) → Pos => f j - x) ⁻¹' {0} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
      rw [hset]
      exact isClosed_singleton.preimage hcont
    have hset : {f : Fin (n + 1) → Pos | f j ∈ Metric.closedBall x r \ {x}}
        = {f | f j ∈ Metric.closedBall x r} \ {f | f j = x} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [hset]
    exact hclosed.measurableSet.diff hpt.measurableSet
  have hUniq : MeasurableSet {f : Fin (n + 1) → Pos |
      ∃! j : Fin (n + 1), f j ∈ Metric.closedBall x r \ {x}} := by
    have hset : {f : Fin (n + 1) → Pos |
        ∃! j : Fin (n + 1), f j ∈ Metric.closedBall x r \ {x}}
        = ⋃ j : Fin (n + 1), ({f | f j ∈ Metric.closedBall x r \ {x}} ∩
            ⋂ k ∈ Finset.univ.erase j,
              {f | f k ∈ Metric.closedBall x r \ {x}}ᶜ) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_erase, exists_prop]
      constructor
      · rintro ⟨j, hj, huniq⟩
        refine ⟨j, hj, ?_⟩
        rintro k ⟨hkj, _⟩ hk
        exact hkj (huniq k hk)
      · rintro ⟨j, hj, hall⟩
        refine ⟨j, hj, ?_⟩
        intro k hk
        by_contra hkj
        exact hall k ⟨hkj, Finset.mem_univ k⟩ hk
    rw [hset]
    refine MeasurableSet.iUnion fun j => ?_
    refine (hB j).inter ?_
    refine MeasurableSet.biInter (Finset.univ.erase j).countable_toSet fun k _ => ?_
    exact (hB k).compl
  have hErr : MeasurableSet {f : Fin (n + 1) → Pos |
      t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
        (∑ k : Fin (n + 1), kC (x - f k)) - E0 x‖} := by
    have hkmeas : ∀ k : Fin (n + 1),
        Measurable fun f : Fin (n + 1) → Pos => kC (x - f k) := by
      intro k
      exact trkL_kC_measurable.comp (measurable_const.sub
        (measurable_pi_apply (X := fun _ : Fin (n + 1) => Pos) k))
    have hsum : Measurable fun f : Fin (n + 1) → Pos =>
        ∑ k : Fin (n + 1), kC (x - f k) :=
      Finset.measurable_sum _ fun k _ => hkmeas k
    have hsm : Measurable fun f : Fin (n + 1) → Pos =>
        (((n + 2 : ℕ) : ℝ)⁻¹) • (∑ k : Fin (n + 1), kC (x - f k)) :=
      hsum.const_smul (((n + 2 : ℕ) : ℝ)⁻¹)
    have hfun : Measurable fun f : Fin (n + 1) → Pos =>
        (((n + 2 : ℕ) : ℝ)⁻¹) • (∑ k : Fin (n + 1), kC (x - f k)) - E0 x :=
      hsm.sub measurable_const
    exact (isClosed_le continuous_const continuous_norm).measurableSet.preimage hfun
  have hset : trkM7_singleEvent (n := n) x r t E0
      = {f : Fin (n + 1) → Pos |
          ∃! j : Fin (n + 1), f j ∈ Metric.closedBall x r \ {x}} ∩
        {f : Fin (n + 1) → Pos |
          t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
            (∑ k : Fin (n + 1), kC (x - f k)) - E0 x‖} := by
    ext f
    simp only [trkM7_singleEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hset]
  exact hUniq.inter hErr

/-- **Tag-`0` measure lower bound.** Integrating the single-tag bound over the cube. -/
theorem trkM7_tag0Set_lower {T C₀ m κ ν : ℝ} (hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    {n : ℕ} {R r t A₁ A₂ pmax : ℝ}
    (hR : 1 ≤ R)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcube : ENNReal.ofReal (1 / 2) ≤ (trkL_spatialMeasure fIn) (trkL_cube R))
    (hA₁def : A₁ = trkL_spatialConst C₀ κ * (8 * Real.pi * r))
    (hA₂def : A₂ = trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r))
    (hpmax_def : pmax = trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3)
    (hpmax1 : pmax ≤ 1)
    (ht : 0 < t)
    (hnum : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C₀ ≤ r ^ (-2 : ℝ))
    (hgap : 0 < ((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁))
    (hsmall : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C₀ ^ 2)) /
          (((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁)) ^ 2) ≤ 1 / 2) :
    ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2 * ((1 / (500 * R ^ 3)) * r ^ 3)) ≤
      (Measure.pi fun _ : Fin (n + 2) => trkL_spatialMeasure fIn)
        (trkM7_tag0Set (n := n) R r t (fun x => E 0 x)) := by
  classical
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have := hprob
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμdef
  set E0 : Pos → Pos := fun x => E 0 x with hE0def
  have hE0meas : Measurable E0 := trkM7_E0_measurable hT hdata
  set νm : Measure (Fin (n + 1) → Pos) := Measure.pi fun _ : Fin (n + 1) => μ with hνmdef
  have hprod_meas : MeasurableSet (trkM7_tagProdSet (n := n) R r t E0) :=
    trkM7_tagProdSet_measurable hE0meas
  -- measure of tag0Set is the product-measure integral of the slices
  have hsplit_meas : MeasurableSet (trkM7_tag0Set (n := n) R r t E0) := by
    rw [trkM7_tag0Set_eq_preimage (n := n) R r t E0]
    exact hprod_meas.preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Pos) 0).measurable
  have hmeasure_split : (Measure.pi fun _ : Fin (n + 2) => μ) (trkM7_tag0Set (n := n) R r t E0)
      = (μ.prod νm) (trkM7_tagProdSet (n := n) R r t E0) := by
    rw [trkM7_tag0Set_eq_preimage (n := n) R r t E0,
      ← Measure.map_apply (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (n + 2) => Pos) 0).measurable hprod_meas]
    rw [(trkM7_split0_measurePreserving (n := n + 1) (μ := μ)).map_eq]
  have hfubini : (μ.prod νm) (trkM7_tagProdSet (n := n) R r t E0)
      = ∫⁻ x, νm (Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0) ∂μ :=
    Measure.prod_apply hprod_meas
  -- slice identification
  have hslice : ∀ x : Pos, Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0
      = if x ∈ trkL_cube R then trkM7_singleEvent (n := n) x r t E0 else ∅ := by
    intro x
    by_cases hx : x ∈ trkL_cube R
    · simp only [if_pos hx]
      ext f
      simp only [Set.mem_preimage, trkM7_tagProdSet, trkM7_singleEvent, Set.mem_ofPred_eq,
        Prod.mk.injEq, true_and, hx]
    · simp only [if_neg hx]
      ext f
      simp only [Set.mem_preimage, trkM7_tagProdSet, Set.mem_ofPred_eq, Prod.mk.injEq,
        hx, false_and, Set.mem_empty_iff_false]
  -- pointwise lower bound on the cube
  have hpt_cube : ∀ x ∈ trkL_cube R,
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2) * μ (Metric.closedBall x r)
        ≤ νm (Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0) := by
    intro x hx
    rw [hslice x, if_pos hx]
    set B : Set Pos := Metric.closedBall x r \ {x} with hBdef
    have hBmeas : MeasurableSet B :=
      Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton x)
    have hμx : μ {x} = 0 := trkM7_spatialMeasure_singleton hdata.measurable x
    have hμeq : μ B = μ (Metric.closedBall x r) := by
      rw [hBdef]
      refine measure_sdiff_null' ?_
      exact measure_mono_null Set.inter_subset_right hμx
    have hreal_eq : μ.real B = μ.real (Metric.closedBall x r) := by
      rw [measureReal_def, measureReal_def, hμeq]
    have hsub : B ⊆ Metric.closedBall x r := Set.diff_subset
    have hpmx : μ.real B ≤ pmax := by
      have h1 : μ.real B ≤ μ.real (Metric.closedBall x r) :=
        measureReal_mono hsub (measure_ne_top μ _)
      have h2 : μ.real (Metric.closedBall x r) ≤ pmax := by
        have hball := trkL_spatialMeasure_ball_le (T := T) (C₀ := C₀) (m := m)
          (κ := κ) (ν := ν) hT hC₀ hm hκ hdata x hr0.le
        rw [hpmax_def]
        have hApos : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
        have hnn : 0 ≤ trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3 := by positivity
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hball
        rwa [ENNReal.toReal_ofReal hnn] at hto
      exact h1.trans h2
    have hpmin : μ.real B ≤ μ.real B := le_rfl
    have hsingle := trkM7_singleTag_IsData (T := T) (C₀ := C₀) (m := m) (κ := κ)
      (ν := ν) hT hC₀ hm hκ hdata x (n := n) (r := r) (t := t)
      (A₁ := A₁) (A₂ := A₂) (pmin := μ.real B) (pmax := pmax)
      hr0 hr1 hA₁def hA₂def hpmax1 measureReal_nonneg le_rfl hpmx ht hnum hgap hsmall
    -- rewrite the single-tag lower bound
    refine le_trans ?_ hsingle
    rw [hreal_eq]
    have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
    rw [show ((n + 1 : ℕ) : ℝ) * μ.real (Metric.closedBall x r) / 2
        = ((n + 1 : ℕ) : ℝ) / 2 * μ.real (Metric.closedBall x r) by ring]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2)]
    congr 1
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  -- integrate
  set c : ℝ≥0∞ := ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2) with hcdef
  have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep1 : c * ∫⁻ x in trkL_cube R, μ (Metric.closedBall x r) ∂μ
      ≤ ∫⁻ x, νm (Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0) ∂μ := by
    have hlin : ∫⁻ x in trkL_cube R, c * μ (Metric.closedBall x r) ∂μ
        = c * ∫⁻ x in trkL_cube R, μ (Metric.closedBall x r) ∂μ := by
      rw [lintegral_const_mul' c _ hc_ne_top]
    rw [← hlin]
    calc ∫⁻ x in trkL_cube R, c * μ (Metric.closedBall x r) ∂μ
        ≤ ∫⁻ x in trkL_cube R,
            νm (Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0) ∂μ :=
          setLIntegral_mono' (trkL_cube_measurable R) fun x hx => hpt_cube x hx
      _ ≤ ∫⁻ x, νm (Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0) ∂μ := by
          simpa using lintegral_mono_set (μ := μ) (s := trkL_cube R) (t := Set.univ)
            (f := fun x : Pos => νm (Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0))
            (fun _ _ => Set.mem_univ _)
  -- close-pair lower bound
  have hpair := trkL_pair_close_lower (μ := μ) hR hr0 hr1 hcube
  have hcube_int := trkM7_cube_ball_integral_lower (μ := μ) hR hr0 hr1 hcube hpair
  calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2 * ((1 / (500 * R ^ 3)) * r ^ 3))
      = c * ENNReal.ofReal ((1 / (500 * R ^ 3)) * r ^ 3) := by
        rw [hcdef, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2)]
    _ ≤ c * ∫⁻ x in trkL_cube R, μ (Metric.closedBall x r) ∂μ := by
        gcongr
    _ ≤ ∫⁻ x, νm (Prod.mk x ⁻¹' trkM7_tagProdSet (n := n) R r t E0) ∂μ := hstep1
    _ = (μ.prod νm) (trkM7_tagProdSet (n := n) R r t E0) := hfubini.symm
    _ = (Measure.pi fun _ : Fin (n + 2) => μ) (trkM7_tag0Set (n := n) R r t E0) :=
        hmeasure_split.symm

end VPFPChaos.Tracking.M7

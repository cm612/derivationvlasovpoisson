module

public import VPFPChaos.Tracking.X2.DRowMGF
public import VPFPChaos.Tracking.X2.OmegaEstimates
public import VPFPChaos.Tracking.X2.TailMoment
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# X2: deterministic and probabilistic estimates for the maximal row

This file prepares the maximal-row summand of `trkX2_D`: the pointwise real kernel
`trkX2_rowPhi`, its uniform mean bound under the spatial marginal of `initialMeasure fIn`,
and the identity of the `ℝ≥0∞` row with the `ofReal` of its real counterpart.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The row majorant is measurable along coordinate evaluation maps. -/
lemma trkX2_measurable_rowPhi_comp {N : ℕ} (R : ℝ) (i j : Fin N) :
    Measurable fun X : Fin N → Pos => trkX2_rowPhi R (X i) (X j) := by
  unfold trkX2_rowPhi
  have hnorm : Measurable fun X : Fin N → Pos => ‖X i - X j‖ :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const hnorm
  · exact (hnorm.pow_const 2).inv

/-- The row-tail event is measurable. -/
lemma trkX2_measurable_rowProperty {N : ℕ} (R : ℝ) (i : Fin N) :
    Measurable fun X : Fin N → Pos => ∑ j : Fin N, trkX2_rowPhi R (X i) (X j) := by
  apply Finset.measurable_sum
  intro j _
  exact trkX2_measurable_rowPhi_comp R i j

/-- **Tail bound for one row** from the exponential moment. -/
theorem trkX2_row_tail_le {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) (i : Fin N) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin N => marginalX (initialMeasure fIn))
        {X : Fin N → Pos | s ≤ trkX2_rowReal R N X i}
      ≤ ENNReal.ofReal (Real.exp
          ((N : ℝ) * (((Real.exp 1 - 1) * R ^ 2) * trkX2_rowMeanConst C0 m κ
            - R ^ 2 * s))) := by
  classical
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hνprob : IsProbabilityMeasure (marginalX (initialMeasure fIn)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hμprob
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  subst hn
  set ν : Measure Pos := marginalX (initialMeasure fIn) with hν
  set P : Measure (Fin (n + 1) → Pos) := Measure.pi fun _ : Fin (n + 1) => ν with hP
  set K : ℝ := trkX2_rowMeanConst C0 m κ with hK
  set c : ℝ := (Real.exp 1 - 1) * R ^ 2 with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    have h1 : (0 : ℝ) ≤ Real.exp 1 - 1 := by
      have := Real.add_one_le_exp 1
      linarith
    exact mul_nonneg h1 (sq_nonneg R)
  have hK0 : 0 ≤ K := by rw [hK]; exact trkX2_rowMeanConst_nonneg hC0.le
  set S : (Fin (n + 1) → Pos) → ℝ := fun X =>
    ∑ j : Fin (n + 1), trkX2_rowPhi R (X i) (X j) with hS
  have hSmeas : Measurable S := by
    rw [hS]
    exact trkX2_measurable_rowProperty R i
  let f : (Fin (n + 1) → Pos) → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (Real.exp (R ^ 2 * S X))
  have hfmeas : Measurable f := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Real.continuous_exp.measurable.comp (measurable_const.mul hSmeas)
  -- exponential moment bound
  have hmgf0 := trkX2_row_sum_mgf_le (fIn := fIn) (C0 := C0) (m := m) (κ := κ)
    hmass hfm hnn hC0 hm hκ hbound (R := R) (t := R ^ 2) hR (sq_nonneg R) i
  have htinv : R ^ 2 * (R ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 hR.ne')
  have hmgf : ∫⁻ X, f X ∂P
      ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (c * K))) := by
    have htmp := hmgf0
    rw [htinv] at htmp
    simpa [hP, hν, f, S, c, K] using htmp
  -- Markov inequality
  set a : ℝ := R ^ 2 * ((n + 1 : ℕ) : ℝ) * s with ha
  set Cmark : ℝ≥0∞ := ENNReal.ofReal (Real.exp a) with hCmark
  have hsubset : {X : Fin (n + 1) → Pos | s ≤ trkX2_rowReal R (n + 1) X i}
      ⊆ {X : Fin (n + 1) → Pos | Cmark ≤ f X} := by
    intro X hX
    have hX' : s ≤ (n + 1 : ℝ)⁻¹ * S X := by
      simpa [hS, trkX2_rowReal] using hX
    have hNreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hNpos' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by rw [hNreal]; positivity
    have hX'' : s ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * S X := by
      simpa [hNreal] using hX'
    have hts : R ^ 2 * ((n + 1 : ℕ) : ℝ) * s ≤ R ^ 2 * S X := by
      have h1 : s * ((n + 1 : ℕ) : ℝ) ≤ S X := by
        have hmul := mul_le_mul_of_nonneg_left hX'' hNpos'.le
        rw [← mul_assoc, mul_inv_cancel₀ hNpos'.ne', one_mul] at hmul
        simpa [mul_comm] using hmul
      have h2 : 0 ≤ R ^ 2 := sq_nonneg R
      nlinarith [h1, h2]
    have he := Real.exp_le_exp.mpr hts
    change ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp (R ^ 2 * S X))
    exact ENNReal.ofReal_le_ofReal he
  have hmarkov := mul_meas_ge_le_lintegral (μ := P) hfmeas Cmark
  have h1 : Cmark * P {X : Fin (n + 1) → Pos | s ≤ trkX2_rowReal R (n + 1) X i}
      ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (c * K))) := by
    calc Cmark * P {X : Fin (n + 1) → Pos | s ≤ trkX2_rowReal R (n + 1) X i}
        ≤ Cmark * P {X : Fin (n + 1) → Pos | Cmark ≤ f X} :=
          mul_le_mul_right (measure_mono hsubset) Cmark
      _ ≤ ∫⁻ X, f X ∂P := hmarkov
      _ ≤ _ := hmgf
  -- cancel `Cmark`
  set Cinv : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-a)) with hCinv
  have hCinvC : Cinv * Cmark = 1 := by
    rw [hCinv, hCmark, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have h2 : Cinv * (Cmark * P {X : Fin (n + 1) → Pos | s ≤ trkX2_rowReal R (n + 1) X i})
      ≤ Cinv * ENNReal.ofReal (Real.exp ((n : ℝ) * (c * K))) :=
    mul_le_mul_of_nonneg_left h1 bot_le
  have hleft : Cinv * (Cmark *
      P {X : Fin (n + 1) → Pos | s ≤ trkX2_rowReal R (n + 1) X i})
      = P {X : Fin (n + 1) → Pos | s ≤ trkX2_rowReal R (n + 1) X i} := by
    rw [← mul_assoc, hCinvC, one_mul]
  have hright : Cinv * ENNReal.ofReal (Real.exp ((n : ℝ) * (c * K)))
      = ENNReal.ofReal (Real.exp ((n : ℝ) * (c * K) - a)) := by
    rw [hCinv, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [hleft, hright] at h2
  refine h2.trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [ha, hc, hK]
  have hNreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hKc : 0 ≤ (Real.exp 1 - 1) * R ^ 2 * trkX2_rowMeanConst C0 m κ :=
    mul_nonneg hc0 hK0
  nlinarith [hKc]

/-- A single row of the initial configuration is measurable. -/
lemma trkX2_measurable_row (R : ℝ) (N : ℕ) (i : Fin N) :
    Measurable fun X : Fin N → Pos => trkX2_row R N X i := by
  unfold trkX2_row
  refine measurable_const.mul ?_
  apply Finset.measurable_sum
  intro j _
  have hdist : Measurable fun X : Fin N → Pos => trkX2_dist X i j := by
    unfold trkX2_dist
    exact ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const hdist
  · have hof : Measurable fun X : Fin N → Pos =>
        ENNReal.ofReal (trkX2_dist X i j) := ENNReal.measurable_ofReal.comp hdist
    exact (hof.pow_const 2).inv

/-- The maximal row of the initial configuration is measurable. -/
lemma trkX2_measurable_maxRow (R : ℝ) (N : ℕ) :
    Measurable fun X : Fin N → Pos => trkX2_maxRow R N X := by
  unfold trkX2_maxRow
  exact Measurable.iSup (fun i => trkX2_measurable_row R N i)

/-- Initial positions under `sampleLaw` have law the product of the spatial marginals. -/
lemma trkX2_sampleLaw_initX_event {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) [IsProbabilityMeasure W]
    (S : Set (Fin N → Pos)) (hS : MeasurableSet S) :
    (sampleLaw N fIn W) {ω : Config N × Noise N | trkX2_initX ω ∈ S}
      = (Measure.pi fun _ : Fin N => marginalX (initialMeasure fIn)) S := by
  classical
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hνprob : IsProbabilityMeasure (marginalX (initialMeasure fIn)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hμprob
  have hbase : MeasurePreserving Prod.fst (initialMeasure fIn) (marginalX (initialMeasure fIn)) :=
    ⟨measurable_fst, rfl⟩
  have hpos : MeasurePreserving (fun X : Config N => fun i : Fin N => (X i).1)
      (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (Measure.pi fun _ : Fin N => marginalX (initialMeasure fIn)) :=
    measurePreserving_pi (fun _ : Fin N => initialMeasure fIn)
      (fun _ : Fin N => marginalX (initialMeasure fIn)) (fun _ => hbase)
  have hmeas_f : Measurable fun X : Config N => fun i : Fin N => (X i).1 :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hset : {ω : Config N × Noise N | trkX2_initX ω ∈ S}
      = {X : Config N | (fun i : Fin N => (X i).1) ∈ S} ×ˢ (univ : Set (Noise N)) := by
    ext ω
    constructor
    · intro h; exact ⟨h, trivial⟩
    · intro h; exact h.1
  calc (sampleLaw N fIn W) {ω : Config N × Noise N | trkX2_initX ω ∈ S}
      = (Measure.pi fun _ : Fin N => initialMeasure fIn)
          {X : Config N | (fun i : Fin N => (X i).1) ∈ S} := by
        unfold sampleLaw
        rw [hset, Measure.prod_prod, measure_univ, mul_one]
    _ = ((Measure.pi fun _ : Fin N => initialMeasure fIn).map
          (fun X : Config N => fun i : Fin N => (X i).1)) S := by
        rw [Measure.map_apply hmeas_f hS]
        rfl
    _ = (Measure.pi fun _ : Fin N => marginalX (initialMeasure fIn)) S := by
        rw [hpos.map_eq]

/-- `ofReal s < ofReal r ↔ s < r` for `s, r ≥ 0`. -/
lemma trkX2_ofReal_lt_ofReal_iff_nn {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ENNReal.ofReal s < ENNReal.ofReal r ↔ s < r := by
  rcases hr.eq_or_lt with hr0 | hrpos
  · subst hr0
    constructor
    · intro h
      have h' : ENNReal.ofReal s < (0 : ℝ≥0∞) := by simpa using h
      exfalso
      exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s)) h' 
    · intro h; linarith
  · exact ENNReal.ofReal_lt_ofReal_iff hrpos

/-- The real-valued maximal row. -/
noncomputable def trkX2_maxRowReal (R : ℝ) (N : ℕ) (X : Fin N → Pos) : ℝ :=
  ⨆ i : Fin N, trkX2_rowReal R N X i

/-- A real-valued single row is measurable. -/
lemma trkX2_measurable_rowReal (R : ℝ) (N : ℕ) (i : Fin N) :
    Measurable fun X : Fin N → Pos => trkX2_rowReal R N X i := by
  unfold trkX2_rowReal
  exact measurable_const.mul
    (Finset.measurable_sum _ (fun j _ => trkX2_measurable_rowPhi_comp R i j))

/-- The real-valued maximal row is measurable. -/
lemma trkX2_measurable_maxRowReal (R : ℝ) (N : ℕ) :
    Measurable fun X : Fin N → Pos => trkX2_maxRowReal R N X := by
  unfold trkX2_maxRowReal
  exact Measurable.iSup (fun i => trkX2_measurable_rowReal R N i)

/-- A real-valued row is nonnegative. -/
lemma trkX2_rowReal_nonneg {N : ℕ} (hN : 0 < N) (R : ℝ) (X : Fin N → Pos) (i : Fin N) :
    0 ≤ trkX2_rowReal R N X i := by
  unfold trkX2_rowReal
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact mul_nonneg (inv_nonneg.mpr hNpos.le)
    (Finset.sum_nonneg fun j _ => trkX2_rowPhi_nonneg R (X i) (X j))

/-- The real-valued maximal row is nonnegative. -/
lemma trkX2_maxRowReal_nonneg {N : ℕ} (hN : 1 ≤ N) (R : ℝ) (X : Fin N → Pos) :
    0 ≤ trkX2_maxRowReal R N X := by
  unfold trkX2_maxRowReal
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact Real.iSup_nonneg fun i => trkX2_rowReal_nonneg (by omega) R X i

/-- **Tail bound for the maximal row** under `sampleLaw`. -/
theorem trkX2_maxRow_tail_le {fIn : Phase → ℝ} {C0 m κ : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    (sampleLaw N fIn W)
        {ω : Config N × Noise N |
          s ≤ trkX2_maxRowReal R N (trkX2_initX ω)}
      ≤ ENNReal.ofReal ((N : ℝ) * Real.exp
          ((N : ℝ) * (((Real.exp 1 - 1) * R ^ 2) * trkX2_rowMeanConst C0 m κ
            - R ^ 2 * s))) := by
  classical
  haveI hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hNposNat : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNposNat
  set ν : Measure Pos := marginalX (initialMeasure fIn) with hν
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hνprob : IsProbabilityMeasure ν := by
    rw [hν]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hμprob
  set B : ℝ := Real.exp
    ((N : ℝ) * (((Real.exp 1 - 1) * R ^ 2) * trkX2_rowMeanConst C0 m κ - R ^ 2 * s)) with hB
  have hBnn : 0 ≤ B := Real.exp_pos _ |>.le
  have hmeas_max : Measurable fun X : Fin N → Pos => trkX2_maxRowReal R N X :=
    trkX2_measurable_maxRowReal R N
  have hmeas_set : MeasurableSet
      {X : Fin N → Pos | s ≤ trkX2_maxRowReal R N X} :=
    measurableSet_le measurable_const hmeas_max
  have hsample := trkX2_sampleLaw_initX_event (N := N) (fIn := fIn) (W := W)
    hmass {X : Fin N → Pos | s ≤ trkX2_maxRowReal R N X} hmeas_set
  have hsample_eq : (sampleLaw N fIn W)
        {ω : Config N × Noise N | s ≤ trkX2_maxRowReal R N (trkX2_initX ω)}
      = (Measure.pi fun _ : Fin N => ν)
          {X : Fin N → Pos | s ≤ trkX2_maxRowReal R N X} := by
    have h := hsample
    simp only [Set.mem_setOf_eq] at h
    simpa [hν] using h
  rw [hsample_eq]
  set P : Measure (Fin N → Pos) := Measure.pi fun _ : Fin N => ν with hP
  have hsubset : {X : Fin N → Pos | s ≤ trkX2_maxRowReal R N X}
      ⊆ ⋃ i : Fin N, {X : Fin N → Pos | s ≤ trkX2_rowReal R N X i} := by
    intro X hX
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun i => trkX2_rowReal R N X i) hne
    haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hsup_eq : (⨆ j : Fin N, trkX2_rowReal R N X j) = trkX2_rowReal R N X i := by
      refine le_antisymm ?_ ?_
      · exact ciSup_le (fun j => hi j (Finset.mem_univ j))
      · exact le_ciSup (Set.finite_range _).bddAbove i
    have hX' : s ≤ trkX2_rowReal R N X i := by
      simpa [trkX2_maxRowReal, hsup_eq] using hX
    exact Set.mem_iUnion.2 ⟨i, hX'⟩
  calc P {X : Fin N → Pos | s ≤ trkX2_maxRowReal R N X}
      ≤ P (⋃ i : Fin N, {X : Fin N → Pos | s ≤ trkX2_rowReal R N X i}) :=
        measure_mono hsubset
    _ ≤ ∑ i : Fin N, P {X : Fin N → Pos | s ≤ trkX2_rowReal R N X i} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal B := by
        apply Finset.sum_le_sum
        intro i _
        exact trkX2_row_tail_le hmass hfm hnn hC0 hm hκ hbound hN hR i hs
    _ = (N : ℝ≥0∞) * ENNReal.ofReal B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp
    _ = ENNReal.ofReal ((N : ℝ) * B) := by
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hNpos.le]

end VPFPChaos.Tracking.X2

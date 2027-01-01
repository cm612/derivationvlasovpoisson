module

public import VPFPChaos.Tracking.F1.InitPair
public import VPFPChaos.Tracking.F1.InitMoment

/-!
# Block F1: near-pair union bound for the initial restriction

This file computes the two-coordinate marginal of the product measure and proves the
union bound for the event that some ordered pair of distinct initial positions is within
`1/N`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The two-coordinate marginal of a product measure on `Pos^n` is the product measure. -/
lemma trkF1_pi_map_pair_pos (n : ℕ) (ν : Measure Pos) [IsProbabilityMeasure ν]
    (i j : Fin n) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => ν).map (fun X : Fin n → Pos => (X i, X j)) = ν.prod ν := by
  classical
  let P : (Fin n → Pos) → Pos × Pos := fun X => (X i, X j)
  have hP : Measurable P :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hP (hs.prod ht)]
  have hset : P ⁻¹' (s ×ˢ t) =
      (({i, j} : Finset (Fin n)) : Set (Fin n)).pi
        (fun k => if k = i then s else t) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_prod, P, Set.mem_pi,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hXi, hXj⟩ k hk
      rcases hk with rfl | rfl
      · simpa using hXi
      · simpa [hij.symm] using hXj
    · intro h
      refine ⟨?_, ?_⟩
      · have := h i (by simp)
        simpa using this
      · have := h j (by simp)
        simpa [hij.symm] using this
  rw [hset, Measure.pi_pi_finset]
  rw [Finset.prod_pair hij]
  simp [hij.symm]

/-- The pair small-ball bound transferred to the `n`-particle product law. -/
lemma trkF1_pair_pi_smallBall_le {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => marginalX (initialMeasure fIn))
        {X : Fin n → Pos | ‖X i - X j‖ ≤ ε}
      ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) := by
  classical
  let P : (Fin n → Pos) → Pos × Pos := fun X => (X i, X j)
  have hP : Measurable P :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hDmeas : MeasurableSet {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ε} := by
    have hcont : Continuous fun p : Pos × Pos => ‖p.1 - p.2‖ := by fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hmap := trkF1_pi_map_pair_pos n (marginalX (initialMeasure fIn)) i j hij
  have hmeas_eq : (Measure.pi fun _ : Fin n => marginalX (initialMeasure fIn))
        {X : Fin n → Pos | ‖X i - X j‖ ≤ ε}
      = ((marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn)))
          {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ε} := by
    rw [← hmap, Measure.map_apply hP hDmeas]
    rfl
  rw [hmeas_eq]
  exact trkF1_pair_smallBall_le hfm hCρ hm hρ hε

/-- Union bound for the event that some ordered pair of distinct positions is within
`1/N`. -/
lemma trkF1_near_pi_bound {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :
    ∀ (N n : ℕ), 0 < N → (n : ℝ) ≤ (N : ℝ) →
      (Measure.pi fun _ : Fin n => marginalX (initialMeasure fIn))
          {X : Fin n → Pos | ∃ i j : Fin n, i ≠ j ∧
            ‖X i - X j‖ ≤ (N : ℝ)⁻¹}
        ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) / (N : ℝ)) := by
  classical
  intro N n hN hd
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let ν : Measure Pos := marginalX (initialMeasure fIn)
  let P : Measure (Fin n → Pos) := Measure.pi fun _ : Fin n => ν
  let ε : ℝ := (N : ℝ)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.mpr hNpos.le
  let B : ℝ≥0∞ := ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3)
  have hBnonneg : 0 ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3 := by
    have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
    positivity
  have hpair : ∀ i j : Fin n,
      P {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε} ≤ B := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hempty : {X : Fin n → Pos | i ≠ i ∧ ‖X i - X i‖ ≤ ε} = ∅ := by
        ext X; simp
      rw [hempty, measure_empty]
      exact bot_le
    · have hset : {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε}
          = {X : Fin n → Pos | ‖X i - X j‖ ≤ ε} := by
        ext X; simp [hij]
      rw [hset]
      exact trkF1_pair_pi_smallBall_le hfm hCρ hm hρ hij hε
  have hnear_eq : {X : Fin n → Pos | ∃ i j : Fin n, i ≠ j ∧
        ‖X i - X j‖ ≤ ε}
      = ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          ⋃ j ∈ (Finset.univ : Finset (Fin n)),
            {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  have hstep : P {X : Fin n → Pos | ∃ i j : Fin n, i ≠ j ∧
        ‖X i - X j‖ ≤ ε}
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j ∈ (Finset.univ : Finset (Fin n)),
            P {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε} := by
    rw [hnear_eq]
    calc P (⋃ i ∈ (Finset.univ : Finset (Fin n)),
          ⋃ j ∈ (Finset.univ : Finset (Fin n)),
            {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε})
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
            P (⋃ j ∈ (Finset.univ : Finset (Fin n)),
              {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
            ∑ j ∈ (Finset.univ : Finset (Fin n)),
              P {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε} :=
          Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j ∈ (Finset.univ : Finset (Fin n)), B)
      ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) / (N : ℝ)) := by
    have hsum_eq : (∑ _i ∈ (Finset.univ : Finset (Fin n)),
          ∑ _j ∈ (Finset.univ : Finset (Fin n)), B) = (n : ℝ≥0∞) * ((n : ℝ≥0∞) * B) := by
      rw [Finset.sum_const, Finset.sum_const]
      simp [nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
    rw [hsum_eq]
    have hB_eq : B = ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) := rfl
    have hcast : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hN0 : 0 ≤ (N : ℝ) := hNpos.le
    have hA0 : 0 ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3 := hBnonneg
    rw [hcast, hB_eq]
    rw [← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_mul hn0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (n : ℝ) * (n : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
      mul_le_mul hd hd hn0 hN0
    have h2 : (n : ℝ) * (n : ℝ) * (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3)
        ≤ (N : ℝ) * (N : ℝ) * (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) :=
      mul_le_mul_of_nonneg_right h1 hA0
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have h3 : (N : ℝ) * (N : ℝ) * (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3)
        = Cρ * volume.real (Metric.ball (0 : Pos) 1) / (N : ℝ) := by
      dsimp [ε]
      field_simp [hNne]
    calc (n : ℝ) * ((n : ℝ) * (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3))
        = (n : ℝ) * (n : ℝ)
            * (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) := by ring
      _ ≤ (N : ℝ) * (N : ℝ)
            * (Cρ * volume.real (Metric.ball (0 : Pos) 1) * ε ^ 3) := h2
      _ = Cρ * volume.real (Metric.ball (0 : Pos) 1) / (N : ℝ) := h3
  calc P {X : Fin n → Pos | ∃ i j : Fin n, i ≠ j ∧ ‖X i - X j‖ ≤ ε}
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j ∈ (Finset.univ : Finset (Fin n)),
            P {X : Fin n → Pos | i ≠ j ∧ ‖X i - X j‖ ≤ ε} := hstep
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j ∈ (Finset.univ : Finset (Fin n)), B := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) / (N : ℝ)) := hsum

end VPFPChaos.Tracking.F1

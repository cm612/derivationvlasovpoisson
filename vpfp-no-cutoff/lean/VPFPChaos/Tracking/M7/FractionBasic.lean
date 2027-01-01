module

public import VPFPChaos.Tracking.M7.TagAverage

/-!
# Block L (m7): symmetrisation over labels and the fraction argument

The tag-`0` lower bound is transported to every label by permutation invariance of the
product measure, and then converted by a Markov/first-moment argument into a positive
probability that a fixed fraction of labels has large force error.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open VPFPChaos.Tracking.X2
open scoped NNReal ENNReal

/-- The tag event for label `i` on configurations of `n + 2` positions. -/
def trkM7_tagSet {n : ℕ} (R r t : ℝ) (E0 : Pos → Pos) (i : Fin (n + 2)) :
    Set (Fin (n + 2) → Pos) :=
  {c | c i ∈ trkL_cube R ∧
    (∃! j : Fin (n + 2), j ≠ i ∧ c j ∈ Metric.closedBall (c i) r \ {c i}) ∧
    t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
      (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c j)) - E0 (c i)‖}

/-- The zero-labelled force error reduces to the successor-labelled error. -/
lemma trkM7_sum_erase_zero_eq_succ {n : ℕ} (f : Fin (n + 2) → Pos) (hf0 : f 0 = 0) :
    ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, f j
      = ∑ k : Fin (n + 1), f k.succ := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (n + 2)))
  have h2 := Fin.sum_univ_succ f
  have hsum : f 0 + ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, f j
      = f 0 + ∑ k : Fin (n + 1), f k.succ := by rw [h1, h2]
  exact add_left_cancel hsum

/-- Uniqueness away from zero is equivalent to uniqueness among successors. -/
lemma trkM7_existsUnique_ne_zero_iff_succ {n : ℕ} (P : Fin (n + 2) → Prop) :
    (∃! j : Fin (n + 2), j ≠ 0 ∧ P j) ↔ (∃! k : Fin (n + 1), P k.succ) := by
  constructor
  · rintro ⟨j, ⟨hjne, hjP⟩, huniq⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hjne
    refine ⟨k, hjP, fun l hl => ?_⟩
    have hsne : l.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero l
    have h := huniq l.succ ⟨hsne, hl⟩
    exact Fin.succ_inj.mp h
  · rintro ⟨k, hkP, huniq⟩
    refine ⟨k.succ, ⟨Fin.succ_ne_zero k, hkP⟩, ?_⟩
    rintro j ⟨hjne, hjP⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hjne
    rw [huniq l hjP]

/-- The tag-`0` event equals the `trkM7_tagSet 0` event. -/
lemma trkM7_tagSet_zero_eq {n : ℕ} (R r t : ℝ) (E0 : Pos → Pos) :
    trkM7_tagSet (n := n) R r t E0 0 = trkM7_tag0Set (n := n) R r t E0 := by
  ext c
  have hf0 : (fun j : Fin (n + 2) => kC (c 0 - c j)) 0 = 0 := by simp [kC]
  have hsum := trkM7_sum_erase_zero_eq_succ (fun j : Fin (n + 2) => kC (c 0 - c j)) hf0
  simp only [trkM7_tagSet, trkM7_tag0Set, Set.mem_ofPred_eq]
  rw [trkM7_existsUnique_ne_zero_iff_succ (fun j : Fin (n + 2) =>
    c j ∈ Metric.closedBall (c 0) r \ {c 0})]
  rw [hsum]

/-- Swapping labels preserves the off-diagonal force sum. -/
lemma trkM7_sum_erase_swap {n : ℕ} (i : Fin (n + 2)) (F : Fin (n + 2) → Pos) :
    ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase (0 : Fin (n + 2)),
        F (Equiv.swap 0 i j)
      = ∑ k ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, F k := by
  classical
  set σ := Equiv.swap (0 : Fin (n + 2)) i
  have h1 := Finset.add_sum_erase Finset.univ (fun j => F (σ j))
    (Finset.mem_univ (0 : Fin (n + 2)))
  have h2 := Finset.add_sum_erase Finset.univ F (Finset.mem_univ i)
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hsum : ∑ j : Fin (n + 2), F (σ j) = ∑ k : Fin (n + 2), F k :=
    Equiv.sum_comp σ F
  rw [hσ0] at h1
  have : F i + ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase (0 : Fin (n + 2)),
        F (σ j) = F i + ∑ k ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, F k := by
    rw [h1, h2, hsum]
  exact add_left_cancel this

/-- Uniqueness is invariant under swapping labels. -/
lemma trkM7_existsUnique_swap {n : ℕ} (i : Fin (n + 2)) (P : Fin (n + 2) → Prop) :
    (∃! j : Fin (n + 2), j ≠ 0 ∧ P (Equiv.swap 0 i j))
      ↔ (∃! k : Fin (n + 2), k ≠ i ∧ P k) := by
  classical
  set σ := Equiv.swap (0 : Fin (n + 2)) i
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hσi : σ i = 0 := Equiv.swap_apply_right 0 i
  have hσinv : ∀ x, σ (σ x) = x := fun x => Equiv.swap_apply_self 0 i x
  constructor
  · rintro ⟨j, ⟨hjne, hjP⟩, huniq⟩
    refine ⟨σ j, ⟨?_, hjP⟩, ?_⟩
    · intro h
      apply hjne
      have := congrArg σ h
      simpa [hσinv, hσi] using this
    · intro k hk
      have hkne : σ k ≠ 0 := by
        intro h
        apply hk.1
        have := congrArg σ h
        simpa [hσinv, hσ0] using this
      have hkP : P (σ (σ k)) := by simpa [hσinv] using hk.2
      have h := huniq (σ k) ⟨hkne, hkP⟩
      calc k = σ (σ k) := (hσinv k).symm
        _ = σ j := by rw [h]
  · rintro ⟨k, ⟨hki, hkP⟩, huniq⟩
    refine ⟨σ k, ⟨?_, by simpa [hσinv] using hkP⟩, ?_⟩
    · intro h
      apply hki
      have := congrArg σ h
      simpa [hσinv, hσ0] using this
    · intro j hj
      have hσjne : σ j ≠ i := by
        intro h
        apply hj.1
        have := congrArg σ h
        simpa [hσinv, hσi] using this
      have hEq := huniq (σ j) ⟨hσjne, hj.2⟩
      have := congrArg σ hEq
      simpa [hσinv] using this

/-- Measurability of the tag event for any label. -/
lemma trkM7_tagSet_measurable {n : ℕ} {R r t : ℝ} {E0 : Pos → Pos}
    (hE0 : Measurable E0) (i : Fin (n + 2)) :
    MeasurableSet (trkM7_tagSet (n := n) R r t E0 i) := by
  classical
  have hA : MeasurableSet {c : Fin (n + 2) → Pos | c i ∈ trkL_cube R} :=
    (measurable_pi_apply (X := fun _ : Fin (n + 2) => Pos) i) (trkL_cube_measurable R)
  have hB : ∀ j : Fin (n + 2), MeasurableSet
      {c : Fin (n + 2) → Pos | c j ∈ Metric.closedBall (c i) r \ {c i}} := by
    intro j
    have hcont : Continuous fun c : Fin (n + 2) → Pos => c j - c i :=
      (continuous_apply j).sub (continuous_apply i)
    have hclosed : IsClosed {c : Fin (n + 2) → Pos | c j ∈ Metric.closedBall (c i) r} := by
      have hset : {c : Fin (n + 2) → Pos | c j ∈ Metric.closedBall (c i) r}
          = (fun c : Fin (n + 2) → Pos => c j - c i) ⁻¹' Metric.closedBall (0 : Pos) r := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
          sub_zero, norm_sub_rev]
      rw [hset]
      exact (Metric.isClosed_closedBall (x := (0 : Pos)) (ε := r)).preimage hcont
    have hpt : IsClosed {c : Fin (n + 2) → Pos | c j = c i} := by
      have hset : {c : Fin (n + 2) → Pos | c j = c i}
          = (fun c : Fin (n + 2) → Pos => c j - c i) ⁻¹' {0} := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
      rw [hset]
      exact isClosed_singleton.preimage hcont
    have hset : {c : Fin (n + 2) → Pos | c j ∈ Metric.closedBall (c i) r \ {c i}}
        = {c | c j ∈ Metric.closedBall (c i) r} \ {c | c j = c i} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [hset]
    exact hclosed.measurableSet.diff hpt.measurableSet
  have hUniq : MeasurableSet {c : Fin (n + 2) → Pos |
      ∃! j : Fin (n + 2), j ≠ i ∧ c j ∈ Metric.closedBall (c i) r \ {c i}} := by
    let P : Fin (n + 2) → Set (Fin (n + 2) → Pos) :=
      fun j => {c | c j ∈ Metric.closedBall (c i) r \ {c i}}
    have hset : {c : Fin (n + 2) → Pos |
        ∃! j : Fin (n + 2), j ≠ i ∧ c j ∈ Metric.closedBall (c i) r \ {c i}}
        = ⋃ j ∈ ((Finset.univ : Finset (Fin (n + 2))).erase i),
            (P j ∩ ⋂ k ∈ ((Finset.univ : Finset (Fin (n + 2))).erase i).erase j, (P k)ᶜ) := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_erase]
      constructor
      · rintro ⟨j, ⟨hji, hjP⟩, huniq⟩
        refine ⟨j, ⟨hji, Finset.mem_univ j⟩, hjP, ?_⟩
        rintro k ⟨hkj, hki, _⟩ hkP
        exact hkj (huniq k ⟨hki, hkP⟩)
      · rintro ⟨j, ⟨hji, _⟩, hjP, hall⟩
        refine ⟨j, ⟨hji, hjP⟩, ?_⟩
        intro k ⟨hki, hkP⟩
        by_contra hkj
        exact hall k ⟨hkj, hki, Finset.mem_univ k⟩ hkP
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun j _ => ?_
    refine (hB j).inter ?_
    refine MeasurableSet.biInter (((Finset.univ : Finset (Fin (n + 2))).erase i).erase j).countable_toSet
      fun k _ => ?_
    exact (hB k).compl
  have hErr : MeasurableSet {c : Fin (n + 2) → Pos |
      t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
        (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c j)) -
          E0 (c i)‖} := by
    have hkmeas : ∀ j : Fin (n + 2),
        Measurable fun c : Fin (n + 2) → Pos => kC (c i - c j) := by
      intro j
      exact trkL_kC_measurable.comp
        ((measurable_pi_apply (X := fun _ : Fin (n + 2) => Pos) i).sub
          (measurable_pi_apply (X := fun _ : Fin (n + 2) => Pos) j))
    have hsum : Measurable fun c : Fin (n + 2) → Pos =>
        ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c j) :=
      Finset.measurable_sum _ fun j _ => hkmeas j
    have hsm : Measurable fun c : Fin (n + 2) → Pos =>
        (((n + 2 : ℕ) : ℝ)⁻¹) •
          (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c j)) :=
      hsum.const_smul (((n + 2 : ℕ) : ℝ)⁻¹)
    have hEsub : Measurable fun c : Fin (n + 2) → Pos => E0 (c i) :=
      hE0.comp (measurable_pi_apply (X := fun _ : Fin (n + 2) => Pos) i)
    have hfun : Measurable fun c : Fin (n + 2) → Pos =>
        (((n + 2 : ℕ) : ℝ)⁻¹) •
          (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c j)) -
            E0 (c i) := by
      have h := hsm.sub hEsub
      convert h using 1
    exact (isClosed_le continuous_const continuous_norm).measurableSet.preimage hfun
  have hset : trkM7_tagSet (n := n) R r t E0 i
      = {c : Fin (n + 2) → Pos | c i ∈ trkL_cube R} ∩
        {c : Fin (n + 2) → Pos |
          ∃! j : Fin (n + 2), j ≠ i ∧ c j ∈ Metric.closedBall (c i) r \ {c i}} ∩
        {c : Fin (n + 2) → Pos |
          t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
            (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c j)) -
              E0 (c i)‖} := by
    ext c
    simp only [trkM7_tagSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hset]
  exact (hA.inter hUniq).inter hErr

/-- All tag events have the same product-measure probability. -/
lemma trkM7_tagSet_measure_eq {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    {R r t : ℝ} {E0 : Pos → Pos} (hE0 : Measurable E0) (i : Fin (n + 2)) :
    (Measure.pi fun _ : Fin (n + 2) => μ) (trkM7_tagSet (n := n) R r t E0 i)
      = (Measure.pi fun _ : Fin (n + 2) => μ) (trkM7_tagSet (n := n) R r t E0 0) := by
  classical
  set σ := Equiv.swap (0 : Fin (n + 2)) i
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hmeas : Measurable (fun c : Fin (n + 2) → Pos => fun k => c (σ k)) := by
    refine measurable_pi_iff.mpr fun k => ?_
    exact measurable_pi_apply (X := fun _ : Fin (n + 2) => Pos) (σ k)
  have hpre : (fun c : Fin (n + 2) → Pos => fun k => c (σ k)) ⁻¹'
      trkM7_tagSet (n := n) R r t E0 0 = trkM7_tagSet (n := n) R r t E0 i := by
    ext c
    simp only [Set.mem_preimage, trkM7_tagSet, Set.mem_ofPred_eq]
    have hc0 : c (σ 0) = c i := by rw [hσ0]
    constructor
    · rintro ⟨hc, huniq, herr⟩
      refine ⟨by simpa [hσ0] using hc, ?_, ?_⟩
      · have hq : ∃! j : Fin (n + 2), j ≠ 0 ∧
            c (σ j) ∈ Metric.closedBall (c i) r \ {c i} := by
          simpa [hσ0] using huniq
        exact (trkM7_existsUnique_swap i
          (fun k => c k ∈ Metric.closedBall (c i) r \ {c i})).mp hq
      · have hsum := trkM7_sum_erase_swap i (fun k => kC (c i - c k))
        have herr' : t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
            (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase (0 : Fin (n + 2)),
              kC (c (σ 0) - c (σ j))) - E0 (c (σ 0))‖ := herr
        rw [hσ0] at herr'
        -- sum over `erase 0` of `kC (c i - c (σ j))` equals the sum over `erase i`
        have hsum' : (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase (0 : Fin (n + 2)),
            kC (c i - c (σ j))) =
            ∑ k ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c k) :=
          trkM7_sum_erase_swap i (fun k => kC (c i - c k))
        rw [hsum'] at herr'
        exact herr'
    · rintro ⟨hc, huniq, herr⟩
      refine ⟨by simpa [hσ0] using hc, ?_, ?_⟩
      · have hq : ∃! k : Fin (n + 2), k ≠ i ∧
            c k ∈ Metric.closedBall (c i) r \ {c i} := huniq
        have hq' := (trkM7_existsUnique_swap i
          (fun k => c k ∈ Metric.closedBall (c i) r \ {c i})).mpr hq
        simpa [hσ0] using hq'
      · have hsum' : (∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase (0 : Fin (n + 2)),
            kC (c (σ 0) - c (σ j))) =
            ∑ k ∈ (Finset.univ : Finset (Fin (n + 2))).erase i, kC (c i - c k) := by
          rw [hσ0]
          exact trkM7_sum_erase_swap i (fun k => kC (c i - c k))
        rw [hsum', hσ0]
        exact herr
  rw [← hpre, ← Measure.map_apply hmeas (trkM7_tagSet_measurable hE0 0)]
  rw [trkM7_pi_perm_map (μ := μ) σ]


end VPFPChaos.Tracking.M7

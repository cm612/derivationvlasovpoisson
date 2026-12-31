module

public import VPFPChaos.Tracking.X2.DCompTail

/-!
# X2: measurability and tail of the maximal component size

This file identifies the component event with the union of the measurable parent-code
events, defines the real-valued maximal component size, proves its measurability, and
obtains the union-bound tail estimate over all roots.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- A valid parent-code event gives a lower bound on component size. -/
lemma trkX2_codeEvent_subset_component_ge {N j : ℕ} (hj : 2 ≤ j) {c : ℝ} {i : Fin N}
    {S : Finset (Fin N)} {hcard : S.card = j} {q : Fin j → Fin j}
    (hvalid : trkX2_ValidParent S i j hcard q) {X : Fin N → Pos}
    (hX : X ∈ trkX2_codeEvent c i j S hcard q) :
    j ≤ (trkX2_component (trkX2_R c N) X i).card := by
  classical
  have hreach := trkX2_reach_of_valid_code hj X i hvalid (fun k hk => hX k hk)
  have hSsub : S ⊆ trkX2_component (trkX2_R c N) X i := by
    intro x hx
    have hx' : x ∈ Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hx
    rcases Finset.mem_image.mp hx' with ⟨k, -, rfl⟩
    rw [trkX2_component, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hreach k⟩
  calc j = S.card := hcard.symm
    _ ≤ (trkX2_component (trkX2_R c N) X i).card := Finset.card_le_card hSsub

/-- Every large component contains a valid parent code. -/
lemma trkX2_component_ge_subset_codeEvent {N j : ℕ} (hj : 2 ≤ j) {c : ℝ} {i : Fin N}
    {X : Fin N → Pos}
    (hcomp : j ≤ (trkX2_component (trkX2_R c N) X i).card) :
    ∃ (S : Finset (Fin N)) (hi : i ∈ S) (hcard : S.card = j) (q : Fin j → Fin j),
      trkX2_ValidParent S i j hcard q ∧ X ∈ trkX2_codeEvent c i j S hcard q := by
  classical
  obtain ⟨S, hiS, hScard, q, hvalid, hdist⟩ :=
    trkX2_growth_exists_fin hj X i hcomp
  exact ⟨S, hiS, hScard, q, hvalid, fun k hk => hdist k hk⟩

/-- The set `{X | j ≤ card(component of i)}` is measurable. -/
lemma trkX2_measurableSet_component_ge {N j : ℕ} (hj : 2 ≤ j) (c : ℝ) (i : Fin N) :
    MeasurableSet {X : Fin N → Pos |
      j ≤ (trkX2_component (trkX2_R c N) X i).card} := by
  classical
  let ST := {S : Finset (Fin N) // i ∈ S ∧ S.card = j}
  let QT : ST → Type := fun S => {q : Fin j → Fin j // trkX2_ValidParent S.1 i j S.2.2 q}
  let U : Set (Fin N → Pos) := ⋃ a : Sigma QT,
    trkX2_codeEvent c i j a.1.1 a.1.2.2 a.2.1
  have hEq : {X : Fin N → Pos | j ≤ (trkX2_component (trkX2_R c N) X i).card} = U := by
    ext X
    constructor
    · intro h
      obtain ⟨S, hiS, hScard, q, hvalid, hX⟩ :=
        trkX2_component_ge_subset_codeEvent hj h
      exact Set.mem_iUnion.2 ⟨⟨⟨S, hiS, hScard⟩, ⟨q, hvalid⟩⟩, hX⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨a, ha⟩
      exact trkX2_codeEvent_subset_component_ge hj a.2.2 ha
  rw [hEq]
  exact MeasurableSet.iUnion (fun a =>
    trkX2_measurable_codeEvent c i j a.1.1 a.1.2.2 a.2.1)

/-- Real-valued maximal component size. -/
noncomputable def trkX2_maxCompSizeR (R : ℝ) {N : ℕ} (X : Fin N → Pos) : ℝ :=
  ⨆ i : Fin N, ((trkX2_component R X i).card : ℝ)

/-- The real maximal component size is nonnegative. -/
lemma trkX2_maxCompSizeR_nonneg {N : ℕ} (hN : 1 ≤ N) (R : ℝ) (X : Fin N → Pos) :
    0 ≤ trkX2_maxCompSizeR R X := by
  unfold trkX2_maxCompSizeR
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact Real.iSup_nonneg fun i => Nat.cast_nonneg _

/-- The maximal component size is attained at some particle. -/
lemma trkX2_exists_max_component_card {N : ℕ} (hN : 0 < N) (R : ℝ) (X : Fin N → Pos) :
    ∃ i0 : Fin N,
      trkX2_maxCompSizeR R X = ((trkX2_component R X i0).card : ℝ) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun i => ((trkX2_component R X i).card : ℝ))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine ⟨i0, le_antisymm ?_ ?_⟩
  · exact ciSup_le (fun i => hmax i (Finset.mem_univ i))
  · exact le_ciSup (f := fun i : Fin N => ((trkX2_component R X i).card : ℝ))
      (Set.finite_range _).bddAbove i0

/-- The `ENNReal` maximal component size is the cast of its real counterpart. -/
lemma trkX2_maxCompSize_eq_ofReal {N : ℕ} (hN : 0 < N) (R : ℝ) (X : Fin N → Pos) :
    trkX2_maxCompSize R X = ENNReal.ofReal (trkX2_maxCompSizeR R X) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold trkX2_maxCompSize
  obtain ⟨i0, hmax⟩ := trkX2_exists_max_component_card hN R X
  rw [hmax]
  have hcast : ((trkX2_component R X i0).card : ℝ≥0∞)
      = ENNReal.ofReal ((trkX2_component R X i0).card : ℝ) := by
    simp
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i => ?_
    have hle : ((trkX2_component R X i).card : ℝ)
        ≤ ((trkX2_component R X i0).card : ℝ) := by
      rw [← hmax]
      exact le_ciSup (f := fun i : Fin N => ((trkX2_component R X i).card : ℝ))
        (Set.finite_range _).bddAbove i
    rw [show ((trkX2_component R X i).card : ℝ≥0∞)
        = ENNReal.ofReal ((trkX2_component R X i).card : ℝ) from by simp]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [← hcast]
    exact le_ciSup (f := fun i : Fin N => ((trkX2_component R X i).card : ℝ≥0∞))
      (Set.finite_range _).bddAbove i0

/-- Measurability of the real-valued maximal component size. -/
lemma trkX2_measurable_maxCompSizeR {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    Measurable fun X : Fin N → Pos => trkX2_maxCompSizeR (trkX2_R c N) X := by
  classical
  have hNpos : 0 < N := by omega
  refine measurable_of_Ici fun t => ?_
  change MeasurableSet {X : Fin N → Pos | t ≤ trkX2_maxCompSizeR (trkX2_R c N) X}
  by_cases ht : t ≤ 1
  · have hEq : {X : Fin N → Pos | t ≤ trkX2_maxCompSizeR (trkX2_R c N) X} = Set.univ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      refine le_trans ht ?_
      obtain ⟨i0, hmax⟩ := trkX2_exists_max_component_card hNpos (trkX2_R c N) X
      rw [hmax]
      have hi : i0 ∈ trkX2_component (trkX2_R c N) X i0 := by
        rw [trkX2_component, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hcard : 1 ≤ (trkX2_component (trkX2_R c N) X i0).card :=
        Finset.card_pos.mpr ⟨i0, hi⟩
      exact_mod_cast hcard
    rw [hEq]
    exact MeasurableSet.univ
  · push_neg at ht
    let j := Nat.ceil t
    have hj2 : 2 ≤ j := by
      by_contra h
      have hjle : j ≤ 1 := by omega
      have htle : t ≤ (j : ℝ) := Nat.le_ceil t
      have hjcast : (j : ℝ) ≤ 1 := by exact_mod_cast hjle
      linarith
    have hEq : {X : Fin N → Pos | t ≤ trkX2_maxCompSizeR (trkX2_R c N) X}
        = ⋃ i : Fin N, {X : Fin N → Pos |
            j ≤ (trkX2_component (trkX2_R c N) X i).card} := by
      ext X
      constructor
      · intro hX
        obtain ⟨i0, hmax⟩ := trkX2_exists_max_component_card hNpos (trkX2_R c N) X
        change t ≤ trkX2_maxCompSizeR (trkX2_R c N) X at hX
        have htle : t ≤ ((trkX2_component (trkX2_R c N) X i0).card : ℝ) := by
          rwa [hmax] at hX
        have hjle : j ≤ (trkX2_component (trkX2_R c N) X i0).card :=
          Nat.ceil_le.mpr htle
        exact Set.mem_iUnion.2 ⟨i0, hjle⟩
      · intro hX
        rcases Set.mem_iUnion.mp hX with ⟨i, hi⟩
        have h1 : (j : ℝ) ≤ ((trkX2_component (trkX2_R c N) X i).card : ℝ) := by
          exact_mod_cast hi
        have h2 : t ≤ (j : ℝ) := Nat.le_ceil t
        have h3 : (j : ℝ) ≤ trkX2_maxCompSizeR (trkX2_R c N) X := by
          unfold trkX2_maxCompSizeR
          exact le_trans h1 (le_ciSup
            (f := fun i : Fin N => ((trkX2_component (trkX2_R c N) X i).card : ℝ))
            (Set.finite_range _).bddAbove i)
        exact le_trans h2 h3
    rw [hEq]
    exact MeasurableSet.iUnion (fun i => trkX2_measurableSet_component_ge hj2 c i)

/-- **Geometric tail bound for the maximal component size** under `sampleLaw`. -/
theorem trkX2_maxCompSizeR_tail_le {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {j : ℕ} (hj : 2 ≤ j) (hc : 0 < c) :
    (sampleLaw N fIn W)
        {ω : Config N × Noise N |
          (j : ℝ) ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)}
      ≤ ENNReal.ofReal ((N : ℝ) * (j : ℝ) *
          (2 * Real.exp 1 * trkX2_edgeLeafConst C0 κ c) ^ (j - 1)) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsub : {ω : Config N × Noise N |
        (j : ℝ) ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)}
      ⊆ ⋃ i : Fin N, {ω : Config N × Noise N |
          j ≤ (trkX2_component (trkX2_R c N) (trkX2_initX ω) i).card} := by
    intro ω hω
    obtain ⟨i0, hmax⟩ := trkX2_exists_max_component_card (by omega : 0 < N)
      (trkX2_R c N) (trkX2_initX ω)
    change (j : ℝ) ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω) at hω
    have hjleR : (j : ℝ) ≤
        ((trkX2_component (trkX2_R c N) (trkX2_initX ω) i0).card : ℝ) := by
      rwa [hmax] at hω
    have hjle : j ≤ (trkX2_component (trkX2_R c N) (trkX2_initX ω) i0).card :=
      Nat.cast_le.mp hjleR
    exact Set.mem_iUnion.2 ⟨i0, hjle⟩
  calc (sampleLaw N fIn W)
        {ω : Config N × Noise N |
          (j : ℝ) ≤ trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)}
      ≤ (sampleLaw N fIn W) (⋃ i : Fin N, {ω : Config N × Noise N |
          j ≤ (trkX2_component (trkX2_R c N) (trkX2_initX ω) i).card}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin N, (sampleLaw N fIn W)
          {ω : Config N × Noise N |
            j ≤ (trkX2_component (trkX2_R c N) (trkX2_initX ω) i).card} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal ((j : ℝ) *
          (2 * Real.exp 1 * trkX2_edgeLeafConst C0 κ c) ^ (j - 1)) := by
        apply Finset.sum_le_sum
        intro i _
        exact trkX2_component_card_tail_le hW hmass hfm hnn hC0 hm hκ hbound hN hj hc i
    _ = ENNReal.ofReal ((N : ℝ) * ((j : ℝ) *
          (2 * Real.exp 1 * trkX2_edgeLeafConst C0 κ c) ^ (j - 1))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show (↑(Fintype.card (Fin N)) : ℝ≥0∞) = (N : ℝ≥0∞) by simp]
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hNpos.le]
    _ = ENNReal.ofReal ((N : ℝ) * (j : ℝ) *
          (2 * Real.exp 1 * trkX2_edgeLeafConst C0 κ c) ^ (j - 1)) := by
        congr 1
        ring

end VPFPChaos.Tracking.X2

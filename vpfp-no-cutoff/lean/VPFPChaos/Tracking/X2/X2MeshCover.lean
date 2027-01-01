module

public import VPFPChaos.Tracking.X2.X2CutoffAlgebra

/-!
# X2: the increasing cutoff good events cover almost every continuous collision-free path

We choose explicit cutoff parameters `R n = M n = n + 1`,
`ρ n = 1 / (2 (n + 2))`, and define good events using the smaller closed boxes
`R n / 2`, `M n / 2`, `2 ρ n`, checked at rational times.  On a continuous
collision-free path on `[s, t]` these events eventually hold; the closed-box
formulation makes them measurable and their strict inclusion in the open
cutoff box gives the neighbourhood equality of the cuts.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- Position radius of the cutoff at level `n`. -/
noncomputable def trkX2_cutR (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Velocity radius of the cutoff at level `n`. -/
noncomputable def trkX2_cutM (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Collision scale of the cutoff at level `n`. -/
noncomputable def trkX2_cutρ (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 2))

/-- Position radius of the smaller good event at level `n`. -/
noncomputable def trkX2_evR (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

/-- Velocity radius of the smaller good event at level `n`. -/
noncomputable def trkX2_evM (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

/-- Collision scale of the smaller good event at level `n`. -/
noncomputable def trkX2_evρ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

lemma trkX2_cutρ_pos (n : ℕ) : 0 < trkX2_cutρ n := by
  unfold trkX2_cutρ
  have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  positivity

lemma trkX2_cutM_pos (n : ℕ) : 0 < trkX2_cutM n := by
  unfold trkX2_cutM
  positivity

lemma trkX2_cutR_nonneg (n : ℕ) : 0 ≤ trkX2_cutR n := by
  unfold trkX2_cutR
  positivity

/-- A point of the good event box lies in the open cutoff box. -/
lemma trkX2_eventBox_subset_openBox {N : ℕ} {n : ℕ} {z : Config N}
    (hz : trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) z) :
    trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have h := hz.1 i
    have hgoal : trkX2_evR n < trkX2_cutR n := by
      unfold trkX2_evR trkX2_cutR
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_le_of_lt h hgoal
  · have h := hz.2.1 i
    have hgoal : trkX2_evM n < trkX2_cutM n := by
      unfold trkX2_evM trkX2_cutM
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_le_of_lt h hgoal
  · have h := hz.2.2 i j hij
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2ρ : 2 * trkX2_cutρ n = trkX2_evρ n := by
      unfold trkX2_cutρ trkX2_evρ
      field_simp
    have hlt : trkX2_evρ n < 2 * trkX2_evρ n := by
      have hp : 0 < trkX2_evρ n := by unfold trkX2_evρ; positivity
      linarith
    rw [h2ρ]
    exact lt_of_lt_of_le hlt h

/-- The set of configurations in a closed separated box is closed. -/
lemma trkX2_isClosed_goodBox (N : ℕ) (R M ρ : ℝ) :
    IsClosed {z : Config N | trkX2_GoodBox N R M ρ z} := by
  have h1 : IsClosed {z : Config N | ∀ i, ‖(z i).1‖ ≤ R} := by
    have heq : {z : Config N | ∀ i, ‖(z i).1‖ ≤ R} =
        ⋂ i : Fin N, {z : Config N | ‖(z i).1‖ ≤ R} := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le ((trkX2_projX N i).continuous.norm) continuous_const
  have h2 : IsClosed {z : Config N | ∀ i, ‖(z i).2‖ ≤ M} := by
    have heq : {z : Config N | ∀ i, ‖(z i).2‖ ≤ M} =
        ⋂ i : Fin N, {z : Config N | ‖(z i).2‖ ≤ M} := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le ((trkX2_projV N i).continuous.norm) continuous_const
  have h3 : IsClosed {z : Config N | ∀ i j, i ≠ j → 2 * ρ ≤ ‖(z i).1 - (z j).1‖} := by
    have heq : {z : Config N | ∀ i j, i ≠ j → 2 * ρ ≤ ‖(z i).1 - (z j).1‖} =
        ⋂ i : Fin N, ⋂ j : Fin N,
          {z : Config N | i = j ∨ 2 * ρ ≤ ‖(z i).1 - (z j).1‖} := by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h i j
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr (h i j hij)
      · intro h i j hij
        rcases h i j with h' | h'
        · exact absurd h' hij
        · exact h' 
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have hcont : Continuous fun z : Config N => ‖(z i).1 - (z j).1‖ :=
      ((trkX2_projX N i) - (trkX2_projX N j)).continuous.norm
    by_cases hij : i = j
    · have hset : {z : Config N | i = j ∨ 2 * ρ ≤ ‖(z i).1 - (z j).1‖} = Set.univ := by
        ext z; simp [hij]
      rw [hset]; exact isClosed_univ
    · have hset : {z : Config N | i = j ∨ 2 * ρ ≤ ‖(z i).1 - (z j).1‖} =
          {z : Config N | 2 * ρ ≤ ‖(z i).1 - (z j).1‖} := by
        ext z; simp [hij]
      rw [hset]
      exact isClosed_le continuous_const hcont
  have heq : {z : Config N | trkX2_GoodBox N R M ρ z} =
      {z : Config N | ∀ i, ‖(z i).1‖ ≤ R} ∩
        {z : Config N | ∀ i, ‖(z i).2‖ ≤ M} ∩
        {z : Config N | ∀ i j, i ≠ j → 2 * ρ ≤ ‖(z i).1 - (z j).1‖} := by
    ext z
    simp [trkX2_GoodBox, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

/-- The measurable set of configurations in a closed separated box. -/
lemma trkX2_measurableSet_goodBox (N : ℕ) (R M ρ : ℝ) :
    MeasurableSet {z : Config N | trkX2_GoodBox N R M ρ z} :=
  (trkX2_isClosed_goodBox N R M ρ).measurableSet

/-- The good event at level `n`: closed separated boxes at both endpoints and
at all rational times in `[s, t]`. -/
def trkX2_goodEvent (N : ℕ) (Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase)
    (s t : ℝ) (n : ℕ) : Set (Config N × Noise N) :=
  {p | trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
        (Z (Real.toNNReal s) p) ∧
      trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
        (Z (Real.toNNReal t) p) ∧
      ∀ q : ℚ, s ≤ (q : ℝ) → (q : ℝ) ≤ t →
        trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
          (Z (Real.toNNReal (q : ℝ)) p)}

/-- The good events increase with the level. -/
lemma trkX2_goodEvent_mono {N : ℕ}
    {Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase} {s t : ℝ} (n : ℕ) :
    trkX2_goodEvent N Z s t n ⊆ trkX2_goodEvent N Z s t (n + 1) := by
  intro p hp
  have hR : trkX2_evR n ≤ trkX2_evR (n + 1) := by
    unfold trkX2_evR; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hM : trkX2_evM n ≤ trkX2_evM (n + 1) := by
    unfold trkX2_evM; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hρ : trkX2_evρ (n + 1) ≤ trkX2_evρ n := by
    unfold trkX2_evρ
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    linarith
  have hbox : ∀ z : Config N,
      trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) z →
      trkX2_GoodBox N (trkX2_evR (n + 1)) (trkX2_evM (n + 1)) (trkX2_evρ (n + 1)) z := by
    intro z hz
    refine ⟨fun i => (hz.1 i).trans hR, fun i => (hz.2.1 i).trans hM,
      fun i j hij => ?_⟩
    exact (by linarith [hρ] : 2 * trkX2_evρ (n + 1) ≤ 2 * trkX2_evρ n).trans
      (hz.2.2 i j hij)
  exact ⟨hbox _ hp.1, hbox _ hp.2.1, fun q hsq hqt => hbox _ (hp.2.2 q hsq hqt)⟩

/-- Measurability of the good events. -/
lemma trkX2_goodEvent_measurable {N : ℕ}
    {Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase}
    (hZ : ∀ u : ℝ≥0, Measurable (Z u)) (s t : ℝ) (n : ℕ) :
    MeasurableSet (trkX2_goodEvent N Z s t n) := by
  classical
  have hBox : ∀ u : ℝ≥0,
      MeasurableSet {p : Config N × Noise N |
        trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) (Z u p)} :=
    fun u => (trkX2_measurableSet_goodBox N _ _ _).preimage (hZ u)
  have heq : trkX2_goodEvent N Z s t n =
      ({p : Config N × Noise N | trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n)
          (trkX2_evρ n) (Z (Real.toNNReal s) p)} ∩
        {p : Config N × Noise N | trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n)
          (trkX2_evρ n) (Z (Real.toNNReal t) p)}) ∩
      Set.iInter (fun q : ℚ => {p : Config N × Noise N |
        ¬ (s ≤ (q : ℝ) ∧ (q : ℝ) ≤ t) ∨
        trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
          (Z (Real.toNNReal (q : ℝ)) p)}) := by
    ext p
    simp only [trkX2_goodEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union]
    constructor
    · intro h
      refine ⟨⟨h.1, h.2.1⟩, fun q => ?_⟩
      by_cases hq : s ≤ (q : ℝ) ∧ (q : ℝ) ≤ t
      · exact Or.inr (h.2.2 q hq.1 hq.2)
      · exact Or.inl hq
    · intro h
      refine ⟨h.1.1, h.1.2, fun q hsq hqt => ?_⟩
      rcases h.2 q with h' | h'
      · exact absurd ⟨hsq, hqt⟩ h'
      · exact h' 
  rw [heq]
  refine MeasurableSet.inter ((hBox (Real.toNNReal s)).inter (hBox (Real.toNNReal t))) ?_
  refine MeasurableSet.iInter fun (q : ℚ) => ?_
  by_cases hq : s ≤ (q : ℝ) ∧ (q : ℝ) ≤ t
  · have hset : {p : Config N × Noise N | ¬ (s ≤ (q : ℝ) ∧ (q : ℝ) ≤ t) ∨
        trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
          (Z (Real.toNNReal (q : ℝ)) p)} =
        {p | trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
          (Z (Real.toNNReal (q : ℝ)) p)} := by
      ext p; simp [hq]
    rw [hset]
    exact hBox (Real.toNNReal (q : ℝ))
  · have hset : {p : Config N × Noise N | ¬ (s ≤ (q : ℝ) ∧ (q : ℝ) ≤ t) ∨
        trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
          (Z (Real.toNNReal (q : ℝ)) p)} = Set.univ := by
      ext p; simp [hq]
    rw [hset]
    exact MeasurableSet.univ

/-- On a continuous collision-free path on `[s,t]` the rational good events
eventually hold. -/
theorem trkX2_goodEvent_exists_of_continuous {N : ℕ} (hN : 0 < N)
    {Z : ℝ≥0 → (Config N × Noise N) → Fin N → Phase} {s t : ℝ} {p : Config N × Noise N}
    (hst : s ≤ t)
    (hcont : ContinuousOn (fun u : ℝ => Z (Real.toNNReal u) p) (Icc s t))
    (hsep : ∀ u ∈ Icc s t, ∀ i j : Fin N, i ≠ j →
      (Z (Real.toNNReal u) p i).1 ≠ (Z (Real.toNNReal u) p j).1) :
    ∃ n0 : ℕ, ∀ n ≥ n0, p ∈ trkX2_goodEvent N Z s t n := by
  classical
  -- Uniform configuration bound from compactness of `[s, t]`.
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t)
    (f := fun u : ℝ => Z (Real.toNNReal u) p) hcont
  let B' : ℝ := max B 0
  -- Pairwise separation lower bounds from compactness and no collision.
  have hpair : ∀ i j : Fin N, ∃ δ > 0, i ≠ j → ∀ u ∈ Icc s t,
      δ ≤ ‖(Z (Real.toNNReal u) p i).1 - (Z (Real.toNNReal u) p j).1‖ := by
    intro i j
    by_cases hij : i = j
    · refine ⟨1, by norm_num, fun hne => False.elim (absurd hij hne)⟩
    · have hcontf : ContinuousOn
          (fun u : ℝ => ‖(Z (Real.toNNReal u) p i).1 - (Z (Real.toNNReal u) p j).1‖)
          (Icc s t) := by
        have hsub : Continuous fun z : Config N => (z i).1 - (z j).1 :=
          ((trkX2_projX N i) - (trkX2_projX N j)).continuous
        exact (hsub.comp_continuousOn hcont).norm
      obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn
        (s := Icc s t) (Set.nonempty_Icc.mpr hst) hcontf
      have hpos : 0 < ‖(Z (Real.toNNReal u0) p i).1 -
          (Z (Real.toNNReal u0) p j).1‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        exact hsep u0 hu0 i j hij
      exact ⟨‖(Z (Real.toNNReal u0) p i).1 - (Z (Real.toNNReal u0) p j).1‖,
        hpos, fun _ u hu => hmin hu⟩
  let δ : Fin N × Fin N → ℝ := fun q => Classical.choose (hpair q.1 q.2)
  have hδpos : ∀ q : Fin N × Fin N, 0 < δ q := fun q =>
    (Classical.choose_spec (hpair q.1 q.2)).1
  have hδsep : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → ∀ u ∈ Icc s t,
      δ q ≤ ‖(Z (Real.toNNReal u) p q.1).1 - (Z (Real.toNNReal u) p q.2).1‖ :=
    fun q => (Classical.choose_spec (hpair q.1 q.2)).2
  let S : Finset ℝ := Finset.univ.image δ
  let i0 : Fin N := ⟨0, hN⟩
  have hSne : S.Nonempty :=
    ⟨δ (i0, i0), Finset.mem_image.mpr ⟨(i0, i0), Finset.mem_univ _, rfl⟩⟩
  let δmin : ℝ := S.min' hSne
  have hδmin_pos : 0 < δmin := by
    rw [show δmin = S.min' hSne from rfl, Finset.lt_min'_iff]
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨q, -, rfl⟩
    exact hδpos q
  have hδmin_le : ∀ q : Fin N × Fin N, δmin ≤ δ q := by
    intro q
    exact Finset.min'_le S (δ q) (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
  -- Choose the level large enough for the box and separation bounds.
  obtain ⟨nB, hnB⟩ := exists_nat_gt (2 * B')
  obtain ⟨nd, hnd⟩ := exists_nat_gt (2 / δmin)
  refine ⟨max nB nd, fun n hn => ?_⟩
  have hnB_le : nB ≤ n := le_trans (le_max_left _ _) hn
  have hnd_le : nd ≤ n := le_trans (le_max_right _ _) hn
  have hBlt : 2 * B' < (n : ℝ) := lt_of_lt_of_le hnB (by exact_mod_cast hnB_le)
  have hδlt : 2 / δmin < (n : ℝ) := lt_of_lt_of_le hnd (by exact_mod_cast hnd_le)
  have hRbound : B' ≤ trkX2_evR n := by
    unfold trkX2_evR
    linarith
  have hMbound : B' ≤ trkX2_evM n := by
    unfold trkX2_evM
    linarith
  have hgood_all : ∀ u ∈ Icc s t,
      trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
        (Z (Real.toNNReal u) p) := by
    intro u hu
    have hnormu : ‖Z (Real.toNNReal u) p‖ ≤ B' :=
      le_trans (hB u hu) (le_max_left B 0)
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · have h1 : ‖Z (Real.toNNReal u) p i‖ ≤ ‖Z (Real.toNNReal u) p‖ :=
        norm_le_pi_norm _ i
      have h2 : ‖(Z (Real.toNNReal u) p i).1‖ ≤ ‖Z (Real.toNNReal u) p i‖ := by
        rw [Prod.norm_def]; exact le_max_left _ _
      exact le_trans (le_trans h2 h1) (le_trans hnormu hRbound)
    · have h1 : ‖Z (Real.toNNReal u) p i‖ ≤ ‖Z (Real.toNNReal u) p‖ :=
        norm_le_pi_norm _ i
      have h2 : ‖(Z (Real.toNNReal u) p i).2‖ ≤ ‖Z (Real.toNNReal u) p i‖ := by
        rw [Prod.norm_def]; exact le_max_right _ _
      exact le_trans (le_trans h2 h1) (le_trans hnormu hMbound)
    · have hδle : δmin ≤ δ (i, j) := hδmin_le (i, j)
      have hδij := hδsep (i, j) hij u hu
      have h2 : 2 * trkX2_evρ n = 2 / ((n : ℝ) + 2) := by
        unfold trkX2_evρ
        field_simp
      have h3 : 2 / ((n : ℝ) + 2) ≤ δmin := by
        have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hδpos' : 0 < δmin := hδmin_pos
        rw [div_le_iff₀ hnpos]
        have : 2 < δmin * (n : ℝ) := by
          have hmul := mul_lt_mul_of_pos_right hδlt hδpos'
          field_simp at hmul
          linarith
        nlinarith
      rw [h2]
      exact le_trans h3 (le_trans hδle hδij)
  refine ⟨?_, ?_, fun q hsq hqt => ?_⟩
  · have hs_mem : s ∈ Icc s t := ⟨le_rfl, hst⟩
    simpa using hgood_all s hs_mem
  · have ht_mem : t ∈ Icc s t := ⟨hst, le_rfl⟩
    simpa using hgood_all t ht_mem
  · exact hgood_all (q : ℝ) ⟨hsq, hqt⟩

end VPFPChaos.Tracking.X2


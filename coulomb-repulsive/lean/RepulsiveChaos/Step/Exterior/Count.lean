module

public import RepulsiveChaos.Step.Exterior.Row
public import RepulsiveChaos.Infra.Product.P2

/-!
E4 support: neighbour counts in balls of radius `R` around each label.
-/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory ProbabilityTheory Set

variable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}

/-- Indicator that the spatial parts of two phases are within distance `R`. -/
noncomputable def ballInd (R : ℝ) (z z' : Phase) : ℝ :=
  if ‖z.1 - z'.1‖ < R then 1 else 0

lemma ball_real_volume (x : Pos) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.ball x R) = R ^ 3 * ballVol := by
  unfold ballVol
  rw [measureReal_def, Measure.addHaar_ball volume x hR, finrank_pos,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma ballInd_measurable (R : ℝ) :
    Measurable (Function.uncurry (ballInd R)) := by
  unfold ballInd
  have h1 : Measurable fun p : Phase × Phase => ‖p.1.1 - p.2.1‖ :=
    (measurable_fst.comp measurable_fst |>.sub (measurable_fst.comp measurable_snd)).norm
  exact Measurable.ite (measurableSet_lt h1 measurable_const) measurable_const measurable_const

lemma ballInd_mem (R : ℝ) (z z' : Phase) : 0 ≤ ballInd R z z' ∧ ballInd R z z' ≤ 1 := by
  unfold ballInd
  split_ifs <;> norm_num

/-- Mass of a spatial ball: `μ{z' : ‖z.1 - z'.1‖ < R} ≤ ρ̄ · R³ · |B₁|`. -/
lemma ballInd_mass (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {R : ℝ} (hR : 0 ≤ R) (z : Phase) :
    ∫ z', ballInd R z z' ∂(phaseLaw f t) ≤ rhoBound Cd cd * (R ^ 3 * ballVol) := by
  classical
  haveI := phaseLaw_isProb hf ht
  set F : Pos → ℝ := (Metric.ball z.1 R).indicator (1 : Pos → ℝ) with hFdef
  have hFapp : ∀ u : Pos, F u = if ‖z.1 - u‖ < R then 1 else 0 := by
    intro u
    rw [hFdef, Set.indicator_apply]
    by_cases h : ‖z.1 - u‖ < R
    · have : u ∈ Metric.ball z.1 R := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h
      simp [this, h]
    · have : u ∉ Metric.ball z.1 R := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h
      simp [this, h]
  have hFm : Measurable F := measurable_const.indicator measurableSet_ball
  have hFB : ∀ u, ‖F u‖ ≤ 1 := by
    intro u
    rw [hFapp u]
    split_ifs <;> norm_num
  have h1 : ∫ z', ballInd R z z' ∂(phaseLaw f t) = ∫ w : Phase, F w.1 ∂(phaseLaw f t) := by
    congr 1
    ext w
    rw [hFapp]
    rfl
  rw [h1, phaseLaw_fun hf ht hFm hFB]
  have hρ0 : ∀ u : Pos, 0 ≤ CoulombCutoff.spatialDensity f t u := spatial_nonneg hf ht
  have hFi : Integrable F := by
    rw [hFdef]
    exact (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (measure_ball_lt_top.ne) (by simp))
  have hint : Integrable (fun u : Pos => rhoBound Cd cd * F u) := hFi.const_mul _
  calc ∫ u : Pos, CoulombCutoff.spatialDensity f t u • F u
      ≤ ∫ u : Pos, rhoBound Cd cd * F u := by
        refine integral_mono_of_nonneg ?_ hint ?_
        · refine Filter.Eventually.of_forall fun u => ?_
          have hF0 : 0 ≤ F u := by rw [hFapp u]; split_ifs <;> norm_num
          show (0 : ℝ) ≤ CoulombCutoff.spatialDensity f t u • F u
          rw [smul_eq_mul]
          exact mul_nonneg (hρ0 u) hF0
        · refine Filter.Eventually.of_forall fun u => ?_
          have hF0 : 0 ≤ F u := by rw [hFapp u]; split_ifs <;> norm_num
          show CoulombCutoff.spatialDensity f t u • F u ≤ rhoBound Cd cd * F u
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (spatial_le hf ht u) hF0
    _ = rhoBound Cd cd * (R ^ 3 * ballVol) := by
        rw [integral_const_mul, hFdef, integral_indicator_one measurableSet_ball,
          ball_real_volume z.1 hR]

/-- Omission tail at one radius: with probability at least `1 - (N+1) e^{-P0}`, every label
has at most `A + P0` neighbours within distance `R`, where `A = 1 + e² Λ + log N`. -/
lemma ball_count_event (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) {P0 : ℝ} (hP0 : 0 < P0) :
    Measure.pi (fun _ : Fin N => phaseLaw f t)
        {Z | ∃ S : Finset (Fin N),
          (1 + Real.exp 2 * (N * (rhoBound Cd cd * (R ^ 3 * ballVol))) / 1 + Real.log N) *
              S.card + P0 <
            ((omissionNeighbours (ballInd R) Z 1 S).card : ℝ)} ≤
      ENNReal.ofReal ((N + 1) * Real.exp (-P0)) := by
  haveI := phaseLaw_isProb hf ht
  have hρ : 0 ≤ rhoBound Cd cd := rhoBound_nonneg hf.C_pos.le
  have hΛ : 0 ≤ (N : ℝ) * (rhoBound Cd cd * (R ^ 3 * ballVol)) := by
    have := ballVol_nonneg
    positivity
  refine omission_union_tail hN (phaseLaw f t) (ballInd R) (ballInd_measurable R)
    (fun z z' => ballInd_mem R z z') _ 1 P0 hΛ one_pos hP0 ?_
  intro z
  exact mul_le_mul_of_nonneg_left (ballInd_mass hf ht hR z) (Nat.cast_nonneg N)

/-- Dyadic covering: every `s` in `(r, 2^(n+1) r]` lies in some `(2^k r, 2^(k+1) r]`, `k ≤ n`. -/
lemma dyadic_cover {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ s : ℝ, r < s → s ≤ 2 ^ (n + 1) * r → ∃ k ≤ n, 2 ^ k * r < s ∧ s ≤ 2 ^ (k + 1) * r := by
  induction n with
  | zero =>
    intro s h1 h2
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
  | succ n ih =>
    intro s h1 h2
    by_cases hs : s ≤ 2 ^ (n + 1) * r
    · obtain ⟨k, hk, hk1, hk2⟩ := ih s h1 hs
      exact ⟨k, by omega, hk1, hk2⟩
    · refine ⟨n + 1, le_rfl, ?_, h2⟩
      exact lt_of_not_ge hs

/-- Pointwise dyadic majorant of the truncated inverse square on `(r, 1]`. -/
lemma pointwise_dyadic {r : ℝ} (hr : 0 < r) (K : ℕ) (hK : 1 ≤ 2 ^ K * r) {g : ℝ} (hg : 0 ≤ g) :
    (if r < g then (g ^ 2)⁻¹ else 0) ≤
      (if 1 < g then (1 : ℝ) else 0) +
        ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ * (if g < 2 ^ (m + 2) * r then 1 else 0) := by
  classical
  have hnn : 0 ≤ ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
      (if g < 2 ^ (m + 2) * r then (1 : ℝ) else 0) := by
    apply Finset.sum_nonneg
    intro m _
    apply mul_nonneg (by positivity)
    split_ifs <;> norm_num
  have hfirst : 0 ≤ (if 1 < g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases h1 : g ≤ r
  · rw [if_neg (not_lt.mpr h1)]
    linarith
  · push_neg at h1
    by_cases h2 : 1 < g
    · rw [if_pos h1, if_pos h2]
      have : (g ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      linarith
    · push_neg at h2
      rw [if_pos h1]
      rw [if_neg (not_lt.mpr h2)] at *
      have hK0 : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with h0 | h0
        · subst h0; simp at hK; linarith
        · exact h0
      obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
      have hg2 : g ≤ 2 ^ (n + 1) * r := by
        have : 1 ≤ 2 ^ (n + 1) * r := hK
        linarith
      obtain ⟨k, hk, hk1, hk2⟩ := dyadic_cover hr n g h1 hg2
      have hterm : (((2 : ℝ) ^ k * r) ^ 2)⁻¹ * (if g < 2 ^ (k + 2) * r then (1 : ℝ) else 0) ≤
          ∑ m ∈ Finset.range (n + 1), (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
            (if g < 2 ^ (m + 2) * r then (1 : ℝ) else 0) := by
        apply Finset.single_le_sum (f := fun m => (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
          (if g < 2 ^ (m + 2) * r then (1 : ℝ) else 0)) _ (Finset.mem_range.2 (by omega))
        intro m _
        apply mul_nonneg (by positivity)
        split_ifs <;> norm_num
      have hind : g < 2 ^ (k + 2) * r := by
        have : (2 : ℝ) ^ (k + 2) * r = 2 * (2 ^ (k + 1) * r) := by ring
        linarith
      rw [if_pos hind, mul_one] at hterm
      have hpos : 0 < (2 : ℝ) ^ k * r := by positivity
      have hsq : (g ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k * r) ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith
      have hsum_le : (((2 : ℝ) ^ k * r) ^ 2)⁻¹ ≤ ∑ m ∈ Finset.range (n + 1), (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
          (if g < 2 ^ (m + 2) * r then (1 : ℝ) else 0) := hterm
      linarith

/-- Summed dyadic bound on the truncated inverse-square sum over a finite label set. -/
lemma neighbour_sum_bound {N : ℕ} (S : Finset (Fin N)) (g : Fin N → ℝ) (hg : ∀ j, 0 ≤ g j)
    {r : ℝ} (hr : 0 < r) (K : ℕ) (hK : 1 ≤ 2 ^ K * r) (B : ℕ → ℝ)
    (hB : ∀ m < K, ((S.filter (fun j => g j < 2 ^ (m + 2) * r)).card : ℝ) ≤ B m) :
    ∑ j ∈ S, (if r < g j then (g j ^ 2)⁻¹ else 0) ≤
      (S.card : ℝ) + ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ * B m := by
  classical
  calc ∑ j ∈ S, (if r < g j then (g j ^ 2)⁻¹ else 0)
      ≤ ∑ j ∈ S, ((if 1 < g j then (1 : ℝ) else 0) +
          ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
            (if g j < 2 ^ (m + 2) * r then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun j _ => pointwise_dyadic hr K hK (hg j)
    _ = (∑ j ∈ S, (if 1 < g j then (1 : ℝ) else 0)) +
          ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
            (∑ j ∈ S, (if g j < 2 ^ (m + 2) * r then (1 : ℝ) else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
    _ ≤ (S.card : ℝ) + ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ * B m := by
        apply add_le_add
        · rw [Finset.sum_boole]
          have := Finset.card_filter_le S (fun j => 1 < g j)
          exact_mod_cast this
        · apply Finset.sum_le_sum
          intro m hm
          rw [Finset.sum_boole]
          apply mul_le_mul_of_nonneg_left (hB m (Finset.mem_range.1 hm))
          positivity

/-- Good event for all dyadic radii: outside a set of mass `K (N+1) e^{-P0}`, every label has
at most `A_m + P0` particles within `2^(m+2) r`. -/
lemma count_good_event (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) (K : ℕ) {P0 : ℝ} (hP0 : 0 < P0) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => phaseLaw f t) Gᶜ ≤
        (K : ENNReal) * ENNReal.ofReal ((N + 1) * Real.exp (-P0)) ∧
      ∀ Z ∈ G, ∀ i : Fin N, ∀ m < K,
        ((Finset.univ.filter (fun j => j ≠ i ∧
            ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r)).card : ℝ) ≤
          1 + Real.exp 2 * ((N : ℝ) * (rhoBound Cd cd * ((2 ^ (m + 2) * r) ^ 3 * ballVol))) / 1 +
            Real.log N + P0 := by
  classical
  haveI := phaseLaw_isProb hf ht
  let R : ℕ → ℝ := fun m => 2 ^ (m + 2) * r
  let bad : Fin K → Set (Fin N → Phase) := fun m =>
    {Z | ∃ S : Finset (Fin N),
      (1 + Real.exp 2 * (N * (rhoBound Cd cd * ((R m) ^ 3 * ballVol))) / 1 + Real.log N) *
          S.card + P0 < ((omissionNeighbours (ballInd (R m)) Z 1 S).card : ℝ)}
  have hbad_meas : ∀ m, MeasurableSet (bad m) := by
    intro m
    have hset : bad m = ⋃ S : Finset (Fin N),
        {Z | (1 + Real.exp 2 * (N * (rhoBound Cd cd * ((R m) ^ 3 * ballVol))) / 1 +
            Real.log N) * S.card + P0 < ((omissionNeighbours (ballInd (R m)) Z 1 S).card : ℝ)} := by
      ext Z
      simp only [bad, Set.mem_setOf_eq, Set.mem_iUnion]
    rw [hset]
    refine MeasurableSet.iUnion fun S => measurableSet_lt measurable_const ?_
    have hm := omissionNeighbours_measurable (N := N) (ballInd (R m)) (ballInd_measurable (R m)) 1 S
    have hc : Measurable (fun s : Finset (Fin N) => ((s.card : ℕ) : ℝ)) :=
      Measurable.of_discrete
    exact hc.comp hm
  refine ⟨(⋂ m : Fin K, (bad m)ᶜ), MeasurableSet.iInter fun m => (hbad_meas m).compl, ?_, ?_⟩
  · have hc' : (⋂ m : Fin K, (bad m)ᶜ)ᶜ = ⋃ m : Fin K, bad m := by
      rw [Set.compl_iInter]
      simp only [compl_compl]
    rw [hc']
    calc Measure.pi (fun _ : Fin N => phaseLaw f t) (⋃ m : Fin K, bad m)
        ≤ ∑ m : Fin K, Measure.pi (fun _ : Fin N => phaseLaw f t) (bad m) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _m : Fin K, ENNReal.ofReal ((N + 1) * Real.exp (-P0)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact ball_count_event hf ht hN (by positivity) hP0
      _ = (K : ENNReal) * ENNReal.ofReal ((N + 1) * Real.exp (-P0)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · intro Z hZ i m hm
    have hZm : Z ∉ bad ⟨m, hm⟩ := Set.mem_iInter.1 hZ ⟨m, hm⟩
    have hS : ¬ ((1 + Real.exp 2 * (N * (rhoBound Cd cd * ((R m) ^ 3 * ballVol))) / 1 +
            Real.log N) * ({i} : Finset (Fin N)).card + P0 <
          ((omissionNeighbours (ballInd (R m)) Z 1 {i}).card : ℝ)) :=
      fun h => hZm ⟨{i}, h⟩
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hS
    have hS' := not_lt.mp hS
    have hsub : Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < R m) ⊆
        omissionNeighbours (ballInd (R m)) Z 1 {i} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      unfold omissionNeighbours
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, i, Finset.mem_singleton_self i, hj.2.1, ?_⟩
      unfold ballInd
      rw [if_pos hj.2.2]
    have hcard := Finset.card_le_card hsub
    have hcardR : ((Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r)).card
        : ℝ) ≤ ((omissionNeighbours (ballInd (R m)) Z 1 {i}).card : ℝ) := by
      have : Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r) =
          Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < R m) := rfl
      rw [this]
      exact_mod_cast hcard
    have hA : ((omissionNeighbours (ballInd (R m)) Z 1 {i}).card : ℝ) ≤
        1 + Real.exp 2 * (N * (rhoBound Cd cd * ((R m) ^ 3 * ballVol))) / 1 + Real.log N + P0 := by
      linarith
    exact hcardR.trans hA

end RepulsiveChaos

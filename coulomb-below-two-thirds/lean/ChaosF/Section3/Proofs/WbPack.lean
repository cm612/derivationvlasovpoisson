module

public import ChaosF.Section3.Proofs.WbDefs

/-! # Part F, Section 3: packing of the exponential weight (FILE WbPack, prefix `wb_`)

Centres at mutual distance `≥ 1` in a finite-dimensional normed space: at most `(2R+1)^d`
of them lie within distance `R` of a point (the balls of radius `1/2` around them are disjoint
and lie in a ball of radius `R + 1/2`).  Summing over the shells `m ≤ ‖q - p α‖ < m + 1` gives
a bound for `∑ exp(-‖q - p α‖)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Metric

/-- Counting of separated centres in a ball. -/
lemma wb_count (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (p : Fin n → E) (hp : ∀ α α', α ≠ α' → 1 ≤ ‖p α - p α'‖) (q : E) {R : ℝ} (hR : 0 ≤ R) :
    ((univ.filter fun α => ‖q - p α‖ ≤ R).card : ℝ) ≤ (2 * R + 1) ^ Module.finrank ℝ E := by
  classical
  by_cases hE : Nontrivial E
  swap
  · rw [not_nontrivial_iff_subsingleton] at hE
    have h1 : (univ.filter fun α => ‖q - p α‖ ≤ R).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a _ b _
      by_contra hab
      have h2 := hp a b hab
      have h0 : p a - p b = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero] at h2
      linarith
    rw [Module.finrank_zero_of_subsingleton, pow_zero]
    exact_mod_cast h1
  haveI := hE
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure E, μ = (Module.finBasis ℝ E).addHaar := ⟨_, rfl⟩
  haveI : μ.IsAddHaarMeasure := by rw [hμ]; infer_instance
  have hc0 : μ (ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hctop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : ((univ.filter fun α => ‖q - p α‖ ≤ R : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun α => ball (p α) (1 / 2 : ℝ)) := by
    intro a _ b _ hab
    show Disjoint (ball (p a) (1 / 2 : ℝ)) (ball (p b) (1 / 2 : ℝ))
    rw [Set.disjoint_left]
    intro z hza hzb
    rw [mem_ball, dist_eq_norm] at hza hzb
    have h1 := hp a b hab
    have h2 : ‖p a - p b‖ ≤ ‖p a - z‖ + ‖z - p b‖ := by
      calc ‖p a - p b‖ = ‖(p a - z) + (z - p b)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev (p a) z] at h2
    linarith
  have hsub : ∀ α ∈ (univ.filter fun α => ‖q - p α‖ ≤ R : Finset (Fin n)),
      ball (p α) (1 / 2 : ℝ) ⊆ ball q (R + 1 / 2) := by
    intro α hα z hz
    have hα' : ‖q - p α‖ ≤ R := (Finset.mem_filter.mp hα).2
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h2 : ‖z - q‖ ≤ ‖z - p α‖ + ‖p α - q‖ := by
      calc ‖z - q‖ = ‖(z - p α) + (p α - q)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev (p α) q] at h2
    linarith
  have hsum : μ (⋃ α ∈ (univ.filter fun α => ‖q - p α‖ ≤ R : Finset (Fin n)), ball (p α) (1 / 2 : ℝ))
      = ∑ α ∈ univ.filter (fun α => ‖q - p α‖ ≤ R), μ (ball (p α) (1 / 2 : ℝ)) :=
    measure_biUnion_finset hdisj (fun α _ => measurableSet_ball)
  have hle : μ (⋃ α ∈ (univ.filter fun α => ‖q - p α‖ ≤ R : Finset (Fin n)), ball (p α) (1 / 2 : ℝ))
      ≤ μ (ball q (R + 1 / 2)) := measure_mono (iUnion₂_subset fun α hα => hsub α hα)
  have hball : ∀ (x : E) (r : ℝ), 0 ≤ r →
      μ (ball x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (ball (0 : E) 1) :=
    fun x r hr => Measure.addHaar_ball μ x hr
  rw [hsum, Finset.sum_congr rfl (fun α _ => hball (p α) (1 / 2) (by norm_num)), Finset.sum_const,
    nsmul_eq_mul, hball q (R + 1 / 2) (by linarith)] at hle
  have h2 : ((univ.filter fun α => ‖q - p α‖ ≤ R).card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℝ E)
      * μ (ball (0 : E) 1) ≤ ENNReal.ofReal ((R + 1 / 2) ^ Module.finrank ℝ E) * μ (ball (0 : E) 1) := by
    calc _ = ((univ.filter fun α => ‖q - p α‖ ≤ R).card : ENNReal) *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℝ E) * μ (ball (0 : E) 1)) := by ring
      _ ≤ _ := hle
  have h3 := (ENNReal.mul_le_mul_iff_left hc0 hctop).mp h2
  have h4 : ((univ.filter fun α => ‖q - p α‖ ≤ R).card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℝ E)
      = ENNReal.ofReal (((univ.filter fun α => ‖q - p α‖ ≤ R).card : ℝ) * (1 / 2 : ℝ) ^ Module.finrank ℝ E) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [h4] at h3
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  have hR2 : (1 / 2 : ℝ) ^ Module.finrank ℝ E * 2 ^ Module.finrank ℝ E = 1 := by
    rw [← mul_pow]; norm_num
  have e1 : ((2 * R + 1) ^ Module.finrank ℝ E) = (R + 1 / 2) ^ Module.finrank ℝ E * 2 ^ Module.finrank ℝ E := by
    rw [← mul_pow]; congr 1; ring
  have e2 : ((univ.filter fun α => ‖q - p α‖ ≤ R).card : ℝ)
      = (((univ.filter fun α => ‖q - p α‖ ≤ R).card : ℝ) * (1 / 2 : ℝ) ^ Module.finrank ℝ E) * 2 ^ Module.finrank ℝ E := by
    rw [mul_assoc, hR2, mul_one]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h5 (by positivity)

/-- The shells `m ≤ ‖x‖ < m + 1` have summable weights. -/
lemma wb_summable (d : ℕ) :
    Summable (fun m : ℕ => (2 * (m : ℝ) + 3) ^ d * Real.exp (-(m : ℝ))) := by
  have h1 : Summable (fun m : ℕ => (m : ℝ) ^ d * Real.exp (-(m : ℝ))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul d (r := 1) one_pos
  have h2 : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ d * Real.exp (-(m : ℝ))) := by
    have h3 := ((summable_nat_add_iff 1).mpr h1).mul_left (Real.exp 1)
    refine h3.congr (fun m => ?_)
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    push_cast
    rw [show -((m : ℝ) + 1) = -(m : ℝ) + -1 by ring, Real.exp_add]
    linear_combination ((m : ℝ) + 1) ^ d * Real.exp (-(m : ℝ)) * he
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h2.mul_left ((3 : ℝ) ^ d))
  have hpow : (2 * (m : ℝ) + 3) ^ d ≤ 3 ^ d * ((m : ℝ) + 1) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have he : 0 ≤ Real.exp (-(m : ℝ)) := (Real.exp_pos _).le
  calc (2 * (m : ℝ) + 3) ^ d * Real.exp (-(m : ℝ))
      ≤ (3 ^ d * ((m : ℝ) + 1) ^ d) * Real.exp (-(m : ℝ)) := mul_le_mul_of_nonneg_right hpow he
    _ = 3 ^ d * (((m : ℝ) + 1) ^ d * Real.exp (-(m : ℝ))) := by ring

/-- The packing bound for the exponential weight. -/
lemma wb_sum (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (p : Fin n → E), (∀ α α', α ≠ α' → 1 ≤ ‖p α - p α'‖) → ∀ q : E,
      ∑ α, Real.exp (-‖q - p α‖) ≤ B := by
  refine ⟨∑' m : ℕ, (2 * (m : ℝ) + 3) ^ Module.finrank ℝ E * Real.exp (-(m : ℝ)),
    tsum_nonneg (fun m => by positivity), ?_⟩
  intro n p hp q
  have hM : ∀ α ∈ (univ : Finset (Fin n)), ⌊‖q - p α‖⌋₊ ∈ range (univ.sup (fun α => ⌊‖q - p α‖⌋₊) + 1) := by
    intro α hα
    rw [Finset.mem_range]
    have := Finset.le_sup (f := fun α => ⌊‖q - p α‖⌋₊) hα
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (univ.sup (fun α => ⌊‖q - p α‖⌋₊) + 1))
    (g := fun α => ⌊‖q - p α‖⌋₊) hM (fun α => Real.exp (-((⌊‖q - p α‖⌋₊ : ℕ) : ℝ)))
  calc ∑ α, Real.exp (-‖q - p α‖)
      ≤ ∑ α, Real.exp (-((⌊‖q - p α‖⌋₊ : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro α _
        apply Real.exp_le_exp.mpr
        have := Nat.floor_le (norm_nonneg (q - p α))
        linarith
    _ = ∑ m ∈ range (univ.sup (fun α => ⌊‖q - p α‖⌋₊) + 1),
          ∑ α ∈ univ.filter (fun α => ⌊‖q - p α‖⌋₊ = m), Real.exp (-((m : ℕ) : ℝ)) := by
        rw [← hfib]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro α hα
        rw [(Finset.mem_filter.mp hα).2]
    _ ≤ ∑ m ∈ range (univ.sup (fun α => ⌊‖q - p α‖⌋₊) + 1),
          (2 * (m : ℝ) + 3) ^ Module.finrank ℝ E * Real.exp (-(m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m _
        have hcard := wb_count E p hp q (R := (m : ℝ) + 1) (by positivity)
        have hsub : (univ.filter fun α => ⌊‖q - p α‖⌋₊ = m) ⊆
            (univ.filter fun α => ‖q - p α‖ ≤ (m : ℝ) + 1) := by
          intro α hα
          have hα' : ⌊‖q - p α‖⌋₊ = m := (Finset.mem_filter.mp hα).2
          have h6 := Nat.lt_floor_add_one ‖q - p α‖
          rw [hα'] at h6
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by linarith⟩
        have hcard2 : ((univ.filter fun α => ⌊‖q - p α‖⌋₊ = m).card : ℝ) ≤ (2 * (m : ℝ) + 3) ^ Module.finrank ℝ E := by
          have := Finset.card_le_card hsub
          have h7 : (2 * ((m : ℝ) + 1) + 1) = 2 * (m : ℝ) + 3 := by ring
          rw [h7] at hcard
          exact le_trans (by exact_mod_cast this) hcard
        rw [Finset.sum_const, nsmul_eq_mul]
        have he : 0 ≤ Real.exp (-(m : ℝ)) := (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hcard2 he
    _ ≤ ∑' m : ℕ, (2 * (m : ℝ) + 3) ^ Module.finrank ℝ E * Real.exp (-(m : ℝ)) :=
        (wb_summable _).sum_le_tsum _ (fun m _ => by positivity)

theorem wb_pack : wb_packStmt := by
  intro E _ _ _
  exact wb_sum E

end ChaosF.Proofs



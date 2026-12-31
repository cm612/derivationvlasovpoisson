module

public import RieszChaos.ProofsB.VarConc.VarConcDefs

/-! # Helpers A: total variation, empirical means, interval chains -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

/-- Data processing: a measurable map does not increase the paper's distance. -/
lemma conc_tv_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : α → β) (hg : Measurable g) :
    tvDistPaper (μ.map g) (ν.map g) ≤ tvDistPaper μ ν := by
  have : Nonempty {s : Set β // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  rw [tvDistPaper_eq_iSup_measurableSet (μ.map g) (ν.map g)]
  refine ciSup_le fun s => ?_
  have hs : MeasurableSet (g ⁻¹' s.1) := hg s.2
  have h1 : (μ.map g).real s.1 = μ.real (g ⁻¹' s.1) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hg s.2]
  have h2 : (ν.map g).real s.1 = ν.real (g ⁻¹' s.1) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hg s.2]
  rw [h1, h2]
  exact abs_measureReal_sub_le_tvDistPaper μ ν (g ⁻¹' s.1) hs

/-- The empirical mean is measurable. -/
lemma conc_mean_measurable {N : ℕ} (φ : Phase →ᵇ ℝ) :
    Measurable (fun Z : Config N => concMean φ Z) := by
  unfold concMean
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (φ.continuous.measurable).comp (measurable_pi_apply i)

/-- The sets `{Z | |concMean φ Z - c| ≤ r}` are measurable. -/
lemma conc_set_measurable {N : ℕ} (φ : Phase →ᵇ ℝ) (c r : ℝ) :
    MeasurableSet {Z : Config N | |concMean φ Z - c| ≤ r} :=
  measurableSet_le ((conc_mean_measurable φ).sub_const c).abs measurable_const

/-- For `‖φ‖ ≤ 1` the empirical mean lies in `[-1, 1]`. -/
lemma conc_mean_abs_le {N : ℕ} (φ : Phase →ᵇ ℝ) (hφ : ‖φ‖ ≤ 1) (Z : Config N) :
    |concMean φ Z| ≤ 1 := by
  unfold concMean
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast h
    have hs : |∑ i, φ (Z i)| ≤ N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ i, |φ (Z i)| ≤ 1 := fun i => by
        rw [← Real.norm_eq_abs]
        exact (BoundedContinuousFunction.norm_coe_le_norm φ (Z i)).trans hφ
      calc ∑ i, |φ (Z i)| ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
        _ = N := by simp
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le), inv_mul_le_iff₀ hN]
    simpa using hs

/-- Two intervals which carry mass `≥ 1 - lam` under two probability measures at total
variation distance `≤ 1/8` intersect, provided `lam < 1/4`. -/
lemma conc_intersect {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A B : Set α)
    (hA : MeasurableSet A) (hB : MeasurableSet B) {lam : ℝ} (hlam : lam < 1 / 4)
    (hd : tvDistPaper P Q ≤ 1 / 8) (hPA : 1 - lam ≤ P.real A) (hQB : 1 - lam ≤ Q.real B) :
    (A ∩ B).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact hne
  have hsum : Q.real A + Q.real B ≤ 1 := by
    rw [← measureReal_union hdisj hB]
    exact measureReal_le_one
  have hPQ := abs_measureReal_sub_le_tvDistPaper P Q A hA
  have h3 : P.real A ≤ Q.real A + 1 / 8 := by
    have := (abs_le.1 hPQ).2
    linarith [hd]
  linarith

/-- Chain of intervals: if consecutive laws are at distance `≤ 1/8` and each interval
carries mass `≥ 1 - lam`, the centres satisfy the triangle bound along the chain. -/
lemma conc_chain {α : Type*} [MeasurableSpace α] (m : α → ℝ) (hm : Measurable m)
    (lam : ℝ) (hlam : lam < 1 / 4) (Q : ℕ → Measure α) [∀ j, IsProbabilityMeasure (Q j)]
    (c r : ℕ → ℝ) (n : ℕ)
    (htv : ∀ j < n, tvDistPaper (Q j) (Q (j + 1)) ≤ 1 / 8)
    (hmass : ∀ j ≤ n, 1 - lam ≤ (Q j).real {x | |m x - c j| ≤ r j}) :
    |c 0 - c n| ≤ ∑ j ∈ Finset.range n, (r j + r (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun j hj => htv j (by omega)) (fun j hj => hmass j (by omega))
    have hmeas : ∀ j, MeasurableSet {x : α | |m x - c j| ≤ r j} := fun j =>
      measurableSet_le (((hm.sub_const (c j))).abs) measurable_const
    obtain ⟨x, hxA, hxB⟩ := conc_intersect (Q n) (Q (n + 1))
      {x : α | |m x - c n| ≤ r n} {x : α | |m x - c (n + 1)| ≤ r (n + 1)}
      (hmeas n) (hmeas (n + 1)) hlam (htv n (by omega))
      (hmass n (by omega)) (hmass (n + 1) le_rfl)
    have hstep : |c n - c (n + 1)| ≤ r n + r (n + 1) := by
      have h1 : |c n - m x| ≤ r n := by
        have := hxA
        simp only [Set.mem_setOf_eq] at this
        rw [abs_sub_comm]; exact this
      have h2 : |m x - c (n + 1)| ≤ r (n + 1) := hxB
      calc |c n - c (n + 1)| = |(c n - m x) + (m x - c (n + 1))| := by ring_nf
        _ ≤ |c n - m x| + |m x - c (n + 1)| := abs_add_le _ _
        _ ≤ r n + r (n + 1) := add_le_add h1 h2
    rw [Finset.sum_range_succ]
    calc |c 0 - c (n + 1)| ≤ |c 0 - c n| + |c n - c (n + 1)| := by
          have := abs_sub_le (c 0) (c n) (c (n + 1)); exact this
      _ ≤ _ := add_le_add ih' hstep

end RieszChaos.ProofsB

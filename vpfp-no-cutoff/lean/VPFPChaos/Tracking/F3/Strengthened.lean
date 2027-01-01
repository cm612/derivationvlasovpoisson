module

public import VPFPChaos.Tracking.F3.PathContinuous
public import VPFPChaos.Tracking.F2.Bias

/-!
# Block F3: countable characterization of the stopping time

For a solution path `Z`, the event `t < τ` is equivalent to the initial restriction together
with the existence of a rational margin `1/k > 0` such that the strengthened inequalities
defining `¬bad` hold at all rational times in `[0,t]`.  Continuity along the path makes this
characterization equivalent to having no stopping condition on `[0,t]`; the countable form
is what makes the event measurable in the sample.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Strengthened (margin `1/k`) version of `¬ trkF1_bad`. -/
def trkF3_strengthened (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (k : ℕ) (s : ℝ) : Prop :=
  (∀ i : Fin n, ‖trkF1_c φ (trkF1_a N) N E Z s i‖ ≤
      trkF1_B b N - (1 : ℝ) / (k : ℝ)) ∧
  (∀ i : Fin n, ‖(Z s i).2‖ ≤ (N : ℝ) - (1 : ℝ) / (k : ℝ)) ∧
  (∀ i : Fin n, ‖(Z s i).1‖ ≤ (N : ℝ) ^ (trkF1_J m) - (1 : ℝ) / (k : ℝ)) ∧
  (∀ i j : Fin n, i ≠ j →
      (N : ℝ) ^ (-4 : ℝ) + (1 : ℝ) / (k : ℝ) ≤ ‖(Z s i).1 - (Z s j).1‖)

/-- A finite family of continuous functions strictly below a finite family of thresholds on
a compact nonempty set admits a uniform positive margin. -/
lemma trkF3_finite_margin {ι : Type*} [Fintype ι] {K : Set ℝ}
    (hKc : IsCompact K) (hKne : K.Nonempty) {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) K) {c : ι → ℝ}
    (h : ∀ s ∈ K, ∀ i, f i s < c i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ K, ∀ i, f i s ≤ c i - δ := by
  classical
  by_cases hne : Nonempty ι
  · have hmax : ∀ i, ∃ M : ℝ, ∃ s0 ∈ K, f i s0 = M ∧ ∀ s ∈ K, f i s ≤ M := by
      intro i
      obtain ⟨s0, hs0, hmax⟩ := hKc.exists_isMaxOn hKne (hf i)
      exact ⟨f i s0, s0, hs0, rfl, fun s hs => hmax hs⟩
    choose M s0 hs0 hMs0 hMmax using hmax
    let vals : Finset ℝ := Finset.univ.image (fun i => (c i - M i) / 2)
    have hvals_ne : vals.Nonempty := by
      obtain ⟨i0⟩ := hne
      exact ⟨(c i0 - M i0) / 2, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
    let δ : ℝ := vals.min' hvals_ne
    have hδ_mem : δ ∈ vals := Finset.min'_mem vals hvals_ne
    have hδ_pos : 0 < δ := by
      rw [Finset.mem_image] at hδ_mem
      obtain ⟨i, _, hi⟩ := hδ_mem
      have hlt : f i (s0 i) < c i := h (s0 i) (hs0 i) i
      rw [hMs0 i] at hlt
      rw [← hi]
      linarith
    refine ⟨δ, hδ_pos, fun s hs i => ?_⟩
    have hδle : δ ≤ (c i - M i) / 2 := by
      have hmem : (c i - M i) / 2 ∈ vals :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact Finset.min'_le vals ((c i - M i) / 2) hmem
    have := hMmax i s hs
    linarith
  · refine ⟨1, zero_lt_one, fun s hs i => ?_⟩
    exact (hne ⟨i⟩).elim

/-- If a continuous function on `[0,T]` is bounded by `c` at all rational times in `[0,t]`,
then it is bounded by `c` on `[0,t]`. -/
lemma trkF3_le_of_rat_le {T t c : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) T))
    (hq : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t → f (q : ℝ) ≤ c)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : f s ≤ c := by
  by_contra hle
  have hgt : c < f s := lt_of_not_ge hle
  have hη : 0 < (f s - c) / 2 := by linarith
  by_cases ht_eq : t = 0
  · have hs0 : s = 0 := by linarith [hs.1, hs.2]
    have h0 : f s ≤ c := by
      have hq0 := hq 0 (by norm_num) (by simpa using ht0)
      simpa [hs0] using hq0
    linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 htT⟩
    obtain ⟨δ, hδpos, hδb⟩ :=
      Metric.continuousWithinAt_iff.mp (hf s hsIcc) _ hη
    let L : ℝ := max 0 (s - δ)
    let U : ℝ := min t (s + δ)
    have hLU : L < U := by
      have hLs : L < s ∨ s < U := by
        by_cases hs0 : s = 0
        · right
          have hUpos : 0 < U := by
            have hU : U = min t δ := by dsimp [U]; rw [hs0]; ring_nf
            rw [hU]
            exact lt_min htpos hδpos
          linarith
        · left
          have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have h0s : (0 : ℝ) < s := hspos
          have hsub : s - δ < s := by linarith
          dsimp [L]
          exact max_lt h0s hsub
      rcases hLs with h | h
      · have hLU' : s ≤ U := le_min hs.2 (by linarith)
        linarith
      · have hLs' : L ≤ s := by
          dsimp [L]
          exact max_le hs.1 (by linarith)
        linarith
    obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn hLU
    have hL0 : (0 : ℝ) ≤ L := le_max_left (0 : ℝ) (s - δ)
    have hq0 : 0 ≤ (q : ℝ) := le_trans hL0 (le_of_lt hqL)
    have hqt : (q : ℝ) ≤ t := le_of_lt (lt_of_lt_of_le hqU (min_le_left t (s + δ)))
    have hqIcc : (q : ℝ) ∈ Icc (0 : ℝ) T := ⟨hq0, le_trans hqt htT⟩
    have hdist : dist (q : ℝ) s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have hLle : s - δ ≤ L := le_max_right (0 : ℝ) (s - δ)
        have : s - δ < (q : ℝ) := lt_of_le_of_lt hLle hqL
        linarith
      · have : (q : ℝ) < s + δ := lt_of_lt_of_le hqU (min_le_right t (s + δ))
        linarith
    have hclose := hδb hqIcc hdist
    rw [Real.dist_eq] at hclose
    have hqle := hq q hq0 hqt
    have habs := abs_lt.mp hclose
    linarith [habs.1, habs.2]

/-- There is a natural `k ≥ 1` whose reciprocal is at most any prescribed positive margin. -/
lemma trkF3_exists_nat_inv_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 : ℝ) / (k : ℝ) ≤ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkpos_real : (0 : ℝ) < k := lt_trans (one_div_pos.mpr hδ) hk
  have hkpos : 0 < k := by exact_mod_cast hkpos_real
  refine ⟨k, by omega, ?_⟩
  have h1 : (1 : ℝ) < (k : ℝ) * δ := by
    have h := (div_lt_iff₀ hδ).mp hk
    nlinarith
  have hkpos' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  rw [div_le_iff₀ hkpos']
  nlinarith

end VPFPChaos.Tracking.F3

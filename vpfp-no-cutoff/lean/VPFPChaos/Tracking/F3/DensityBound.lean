module

public import VPFPChaos.Tracking.Interface.F3

/-!
# Block F3: deterministic fresh-cloud density bound

The first conjunct of `trkF3All` bounds the fresh-cloud density
`trkF3_M φ a N G Z s t w'` by `C a⁻³`, uniformly in the sample, the fresh noises and
the position.  It is purely a bound on the mollifier `φ_a`, using `n ≤ N`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A mollifier of `trkF1_Mollifier` is globally bounded with a positive bound. -/
lemma trkF3_moll_bdd (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Pos, |φ x| ≤ M := by
  have hcont : Continuous φ := hφ.contDiff.continuous
  have hcomp : IsCompact (Metric.closedBall (0 : Pos) (1 / 2)) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ (1 / 2 : ℝ)
  · have hmem : x ∈ Metric.closedBall (0 : Pos) (1 / 2) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h := hC x hmem
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have hzero : φ x = 0 := by
      by_contra hn
      exact hx (hφ.support x hn)
    rw [hzero, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- The rescaled mollifier is bounded by `M a⁻³` for `a > 0`. -/
lemma trkF3_phiA_abs_le {φ : Pos → ℝ} {M a : ℝ} (_hM : 0 ≤ M)
    (hφ : ∀ x : Pos, |φ x| ≤ M) (ha : 0 < a) (x : Pos) :
    |trkF1_phiA φ a x| ≤ M * a ^ (-3 : ℝ) := by
  unfold trkF1_phiA
  have ha3pos : 0 < a ^ 3 := by positivity
  rw [abs_mul]
  have hinv : |(a ^ 3)⁻¹| = a ^ (-3 : ℝ) := by
    rw [abs_of_pos (inv_pos.mpr ha3pos)]
    rw [← Real.rpow_natCast a 3, ← Real.rpow_neg ha.le]
    norm_num
  rw [hinv]
  calc a ^ (-3 : ℝ) * |φ (a⁻¹ • x)| ≤ a ^ (-3 : ℝ) * M :=
        mul_le_mul_of_nonneg_left (hφ _) (Real.rpow_nonneg ha.le _)
    _ = M * a ^ (-3 : ℝ) := mul_comm _ _

/-- Deterministic fresh-cloud density bound: the first conjunct of `trkF3All`. -/
theorem trkF3_M_bound (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (a : ℝ), 1 ≤ N → 0 < a → ∀ {n : ℕ}, n ≤ N →
        ∀ (G : trkF2_FlowMap) (Z : ℝ → Config n) (s t : ℝ)
          (w' : Fin n → C(ℝ≥0, Pos)) (x : Pos),
          |trkF3_M φ a N G Z s t w' x| ≤ C * a ^ (-3 : ℝ) := by
  obtain ⟨M, hMpos, hMb⟩ := trkF3_moll_bdd φ hφ
  refine ⟨M, hMpos, ?_⟩
  intro N a hN ha n hn G Z s t w' x
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : 0 ≤ M * a ^ (-3 : ℝ) :=
    mul_nonneg hMpos.le (Real.rpow_nonneg ha.le _)
  unfold trkF3_M
  rw [abs_mul, abs_inv, abs_of_pos hNR]
  have hsum : |∑ i : Fin n,
      trkF1_phiA φ a (x - ((G s t (Z s i) (w' i)) t).1)| ≤
      (n : ℝ) * (M * a ^ (-3 : ℝ)) := by
    calc |∑ i : Fin n, trkF1_phiA φ a (x - ((G s t (Z s i) (w' i)) t).1)|
        ≤ ∑ i : Fin n,
            |trkF1_phiA φ a (x - ((G s t (Z s i) (w' i)) t).1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, M * a ^ (-3 : ℝ) :=
          Finset.sum_le_sum fun i _ => trkF3_phiA_abs_le hMpos.le hMb ha _
      _ = (n : ℝ) * (M * a ^ (-3 : ℝ)) := by simp
  calc (N : ℝ)⁻¹ * |∑ i : Fin n,
        trkF1_phiA φ a (x - ((G s t (Z s i) (w' i)) t).1)|
      ≤ (N : ℝ)⁻¹ * ((n : ℝ) * (M * a ^ (-3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hNR).le
    _ = ((n : ℝ) / (N : ℝ)) * (M * a ^ (-3 : ℝ)) := by ring
    _ ≤ 1 * (M * a ^ (-3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [div_le_one hNR]
        exact_mod_cast hn
    _ = M * a ^ (-3 : ℝ) := one_mul _

end VPFPChaos.Tracking.F3

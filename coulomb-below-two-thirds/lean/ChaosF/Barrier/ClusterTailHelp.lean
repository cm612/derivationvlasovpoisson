module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterTailScales

/-! # Section 13, B5 (cluster tail): small helpers for the assembly.

`ct_speed_id`: `c(2k/N)τ/ε² = c c₀ S` with `S = √(2k/N/ε)`.  `ct_clusterTime_eq`: `τ = c₀ (ε/S)`.
`ct_Smu_le_S`, `ct_gain_hyp`: `S_μ ≤ S` and `√(2B) S_μ ≤ S`.  `ct_clusterTime_nonneg`.  `ct_pos_pos`: `(ClusterStart)`
bound `‖z.1‖ ≤ 3ℓ/2 + δℓ`.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology

theorem ct_S_pos (B : ℝ) (μ : ℕ → ℝ) (ε : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) (hε : 0 < ε N)
    (hk : 1 ≤ halfSize B μ N) :
    0 < Real.sqrt (2 * halfSize B μ N / N / ε N) := by
  apply Real.sqrt_pos.2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : (1 : ℝ) ≤ halfSize B μ N := by exact_mod_cast hk
  positivity

theorem ct_clusterTime_eq (c₀ B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) :
    clusterTime c₀ B μ ε N = c₀ * (ε N / Real.sqrt (2 * halfSize B μ N / N / ε N)) := by
  unfold clusterTime; ring

/-- `c (2k/N) τ / ε² = c c₀ S` with `S = √(2k/N/ε)`. -/
theorem ct_speed_id (c c₀ B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) (hε : 0 < ε N)
    (hk : 1 ≤ halfSize B μ N) :
    c * (2 * (halfSize B μ N : ℝ) / N) * clusterTime c₀ B μ ε N / ε N ^ 2 =
      c * c₀ * Real.sqrt (2 * halfSize B μ N / N / ε N) := by
  have hSp := ct_S_pos B μ ε N hN hε hk
  set S := Real.sqrt (2 * halfSize B μ N / N / ε N) with hSdef
  have hS2 : S ^ 2 = 2 * halfSize B μ N / N / ε N := Real.sq_sqrt (by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 1 ≤ N from hN)
    have : (0 : ℝ) ≤ halfSize B μ N := Nat.cast_nonneg _
    positivity)
  have hkN : 2 * (halfSize B μ N : ℝ) / N = S ^ 2 * ε N := by
    rw [hS2]; field_simp
  rw [ct_clusterTime_eq, ← hSdef, hkN]
  field_simp

/-- `S_μ ≤ S`. -/
theorem ct_Smu_le_S (B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) (hB : 1 ≤ B) (hμ : 1 ≤ μ N) (hN : 1 ≤ N)
    (hε : 0 < ε N) (hk : 1 ≤ halfSize B μ N) :
    Real.sqrt (μ N / (N * ε N)) ≤ Real.sqrt (2 * halfSize B μ N / N / ε N) := by
  obtain ⟨hlo, -, -⟩ := ct_halfSize_bounds B μ N hB hμ
  apply Real.sqrt_le_sqrt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_div]
  apply div_le_div_of_nonneg_right _ (mul_pos hNpos hε).le
  have : μ N ≤ B * μ N := by nlinarith
  linarith

/-- `√(2B)·S_μ ≤ S` (the gain hypothesis of `ct_gain_B`). -/
theorem ct_gain_hyp (B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) (hB : 1 ≤ B) (hμ : 1 ≤ μ N) (hN : 1 ≤ N)
    (hε : 0 < ε N) (hk : 1 ≤ halfSize B μ N) :
    Real.sqrt (2 * B) * Real.sqrt (μ N / (N * ε N)) ≤ Real.sqrt (2 * halfSize B μ N / N / ε N) := by
  obtain ⟨hlo, -, -⟩ := ct_halfSize_bounds B μ N hB hμ
  rw [← Real.sqrt_mul (by linarith)]
  apply Real.sqrt_le_sqrt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_div, show 2 * B * (μ N / (N * ε N)) = 2 * B * μ N / (N * ε N) by ring]
  apply div_le_div_of_nonneg_right _ (mul_pos hNpos hε).le
  linarith

/-- `τ ≥ 0`. -/
theorem ct_clusterTime_nonneg (c₀ B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) (hc₀ : 0 ≤ c₀) (hε : 0 ≤ ε N) :
    0 ≤ clusterTime c₀ B μ ε N := by
  unfold clusterTime
  exact div_nonneg (mul_nonneg hc₀ hε) (Real.sqrt_nonneg _)

/-- `‖z.1‖ ≤ 3ℓ/2 + δℓ` for a label of the cluster start (with `x₀ = 0`). -/
theorem ct_pos_bound {N : ℕ} {P M : Finset (Fin N)} {e : Pos} {ℓ δ : ℝ} {Z : Config N}
    (hC : ClusterStart P M 0 e ℓ δ Z) (he : ‖e‖ = 1) (hℓ : 0 ≤ ℓ) {i : Fin N} (hi : i ∈ P) :
    ‖(Z i).1‖ ≤ 3 * ℓ / 2 + δ * ℓ ∧ ‖(Z i).2‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := hC.plus i hi
  refine ⟨?_, h2⟩
  have hn : ‖(3 * ℓ / 2) • e‖ = 3 * ℓ / 2 := by
    rw [norm_smul, he, Real.norm_of_nonneg (by linarith)]; ring
  have := norm_add_le ((Z i).1 - (3 * ℓ / 2) • e) ((3 * ℓ / 2) • e)
  rw [sub_add_cancel] at this
  have h0 : (0 : Pos) + (3 * ℓ / 2) • e = (3 * ℓ / 2) • e := zero_add _
  rw [h0] at h1
  linarith

/-- `‖z.1‖ ≤ 3ℓ/2 + δℓ` for a label of the minus cluster. -/
theorem ct_neg_bound {N : ℕ} {P M : Finset (Fin N)} {e : Pos} {ℓ δ : ℝ} {Z : Config N}
    (hC : ClusterStart P M 0 e ℓ δ Z) (he : ‖e‖ = 1) (hℓ : 0 ≤ ℓ) {i : Fin N} (hi : i ∈ M) :
    ‖(Z i).1‖ ≤ 3 * ℓ / 2 + δ * ℓ ∧ ‖(Z i).2‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := hC.minus i hi
  refine ⟨?_, h2⟩
  have hn : ‖(3 * ℓ / 2) • e‖ = 3 * ℓ / 2 := by
    rw [norm_smul, he, Real.norm_of_nonneg (by linarith)]; ring
  have hz : (Z i).1 = ((Z i).1 - (0 - (3 * ℓ / 2) • e)) + -((3 * ℓ / 2) • e) := by
    rw [zero_sub, sub_neg_eq_add]; abel
  have key := norm_add_le ((Z i).1 - (0 - (3 * ℓ / 2) • e)) (-((3 * ℓ / 2) • e))
  rw [← hz, norm_neg, hn] at key
  linarith

/-- `N (ℓ) ` with `Rh = N^{-1/3}`: `N Rh³ = 1`. -/
theorem ct_NRh (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  rw [show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp

/-- `Rh = N^{-1/3} ≤ 1` for `N ≥ 1`. -/
theorem ct_Rh_le_one (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

end ChaosF.BarrierProofs

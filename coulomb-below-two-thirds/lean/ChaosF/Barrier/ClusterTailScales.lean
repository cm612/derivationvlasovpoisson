module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B5 (cluster tail): the scales of the cluster construction, as inequalities.

`ct_halfSize_bounds`: `Bμ ≤ k ≤ 2Bμ` for `k = halfSize B μ N`.  `ct_clusterTime_sq`: `τ²·(2k/N) = c₀²ε³` exactly.
`ct_clusterTime_le`: `τ ≤ c₀ ε/S_μ` with `S_μ = √(μ/(Nε))`.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter

theorem ct_halfSize_bounds (B : ℝ) (μ : ℕ → ℝ) (N : ℕ) (hB : 1 ≤ B) (hμ : 1 ≤ μ N) :
    B * μ N ≤ (halfSize B μ N : ℝ) ∧ (halfSize B μ N : ℝ) ≤ 2 * B * μ N ∧ 1 ≤ halfSize B μ N := by
  have hx : 1 ≤ B * μ N := by nlinarith
  have hlo : B * μ N ≤ (halfSize B μ N : ℝ) := Nat.le_ceil (B * μ N)
  have hhi : (⌈B * μ N⌉₊ : ℝ) < B * μ N + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨hlo, ?_, ?_⟩
  · unfold halfSize; linarith
  · unfold halfSize
    exact Nat.ceil_pos.2 (by linarith)

/-- The exact identity `τ² · (2k/N) = c₀² ε³`. -/
theorem ct_clusterTime_sq (c₀ B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) (hε : 0 < ε N)
    (hk : 1 ≤ halfSize B μ N) :
    (clusterTime c₀ B μ ε N) ^ 2 * (2 * halfSize B μ N / N) = c₀ ^ 2 * ε N ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hkpos : (0 : ℝ) < 2 * halfSize B μ N / N := by
    have : (1 : ℝ) ≤ halfSize B μ N := by exact_mod_cast hk
    positivity
  set q : ℝ := 2 * halfSize B μ N / N / ε N with hq
  have hqpos : 0 < q := div_pos hkpos hε
  unfold clusterTime
  rw [div_pow, Real.sq_sqrt hqpos.le]
  have hqe : 2 * (halfSize B μ N : ℝ) / N = q * ε N := by
    rw [hq]; field_simp
  rw [hqe]
  field_simp

/-- `τ ≤ c₀ ε/S_μ`, where `S_μ = √(μ/(Nε))`. -/
theorem ct_clusterTime_le (c₀ B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) (hc₀ : 0 ≤ c₀) (hB : 1 ≤ B)
    (hN : 1 ≤ N) (hε : 0 < ε N) (hμ : 1 ≤ μ N) :
    clusterTime c₀ B μ ε N ≤ c₀ * (ε N / Real.sqrt (μ N / (N * ε N))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hlo, -, -⟩ := ct_halfSize_bounds B μ N hB hμ
  have hmuq : μ N / (N * ε N) ≤ 2 * halfSize B μ N / N / ε N := by
    rw [div_div]
    apply div_le_div_of_nonneg_right _ (mul_pos hNpos hε).le
    have hk0 : (0 : ℝ) ≤ halfSize B μ N := Nat.cast_nonneg _
    have : μ N ≤ B * μ N := by nlinarith
    linarith
  have hsq : 0 < Real.sqrt (μ N / (N * ε N)) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < μ N := by linarith
    positivity)
  unfold clusterTime
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc₀
  apply div_le_div_of_nonneg_left hε.le hsq
  exact Real.sqrt_le_sqrt hmuq

end ChaosF.BarrierProofs

module

public import ChaosF.Section9.Proofs.LngCSlowPair
public import ChaosF.Section9.Proofs.LngCSlowPack
public import ChaosF.Section9.Proofs.LngCSlowProjection
public import ChaosF.Section9.Proofs.LngBInhEncPoint
public import ChaosF.Section2.Proofs.VirialSoftened

/-! Charging the velocity error to sparseSum and the spatial error to the active endpoint. -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

lemma lngC_slow_ratio {F U K ρ : ℝ} (hF : 0 ≤ F) (hU : 0 < U)
    (hK : 0 < K) (hk : K ≤ 10*U) (hρ : 0 ≤ ρ) :
    2 * (F * min ρ U / U^2) ≤ 200 * (F * min ρ K / K^2) := by
  have hm : min ρ U * K^2 ≤ 100 * (min ρ K * U^2) := by
    rcases le_total ρ K with h|h
    · rw [min_eq_left h, show 100 * (ρ * U^2) = ρ * (10*U)^2 by ring]
      gcongr
      exact min_le_left _ _
    · rw [min_eq_right h]
      calc
        _ ≤ U * K^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = U*K*K := by ring
        _ ≤ U*K*(10*U) := by gcongr
        _ ≤ _ := by linarith only [show 0 ≤ K*U^2 by positivity]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hm hF]

lemma lngC_slow_rF {N : ℕ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (d : Pos) :
    ‖charge N • coreForce ζ ε d‖ * ‖d‖ ≤ 8 * (charge N / ε) := by
  have hq := ec_charge_nonneg N
  rw [norm_smul,Real.norm_of_nonneg hq,mul_assoc]
  have h1 : ‖coreForce ζ ε d‖ * ‖d‖ ≤ 8 / ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (coreForce_le_softened_proof ζ hζ hε d)
      (norm_nonneg _)) ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
    nlinarith only [sq_nonneg ε, sq_nonneg ‖d‖, mul_nonneg hε.le (norm_nonneg d)]
  exact (mul_le_mul_of_nonneg_left h1 hq).trans (le_of_eq (by ring))

lemma lngC_slow_mark_dist {a σ u H : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hs : u-σ ∈ Icc 0 a) (z z' : Phase) :
    ‖Sparse.mark a σ u z - Sparse.mark a σ u z'‖ ≤
      Sparse.relSize H z z' + ‖z.1-z'.1‖ / a := by
  have hh : ‖z.2-z'.2‖ ≤ Sparse.relSize H z z' :=
    le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hH.le)
  rw [Prod.norm_def]
  refine max_le ?_ (hh.trans (le_add_of_nonneg_right (by positivity)))
  change ‖a⁻¹ • (z.1 - (u-σ) • z.2) - a⁻¹ • (z'.1 - (u-σ) • z'.2)‖ ≤ _
  rw [← smul_sub, show z.1 - (u-σ) • z.2 - (z'.1 - (u-σ) • z'.2) =
    (z.1-z'.1) - (u-σ) • (z.2-z'.2) by rw [smul_sub]; abel, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) ha.le).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hs.1, add_div, add_comm]
  refine add_le_add ?_ le_rfl
  exact (div_le_iff₀ ha).mpr (by rw [mul_comm (Sparse.relSize H z z')]; exact mul_le_mul hs.2 hh (norm_nonneg _) ha.le)
end ChaosF.Proofs

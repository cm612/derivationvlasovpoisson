module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.ClusterTailHelp
public import ChaosF.Barrier.ClusterTailLimits
public import ChaosF.Barrier.ClusterTailBounds

/-! # Section 13, B5: two scalar helpers for the assembly of `cluster_tail_of`. Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open Filter

/-- `S ≥ 4/a` and `2 Cl ≤ cl (a/2)^θ S^θ` once `S ≥ 1` and `S ≥ 2Cl/(cl (a/2)^θ)`. -/
theorem ct_S_big (θ : ℕ) (hθ : 1 ≤ θ) (cl Cl a S : ℝ) (hcl : 0 < cl) (ha : 0 < a)
    (hS1 : 1 ≤ S) (hS4 : 4 / a ≤ S) (hSb : 2 * Cl / (cl * (a / 2) ^ θ) ≤ S) :
    4 / a ≤ S ∧ 2 * Cl ≤ cl * (a / 2) ^ θ * S ^ θ := by
  refine ⟨hS4, ?_⟩
  have hq : 0 < cl * (a / 2) ^ θ := mul_pos hcl (pow_pos (half_pos ha) _)
  have h1 : 2 * Cl ≤ cl * (a / 2) ^ θ * S := by
    have := (div_le_iff₀ hq).1 hSb
    linarith
  have h2 : S ≤ S ^ θ := le_self_pow₀ hS1 (by omega)
  have h3 : 0 ≤ cl * (a / 2) ^ θ := hq.le
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- `(w+1)^{θ-1} ≤ 2^θ w^{θ-1}` for `w ≥ 1`. -/
theorem ct_cost_w (θ : ℕ) (w : ℝ) (hw : 1 ≤ w) :
    (w + 1) ^ (θ - 1) ≤ 2 ^ θ * w ^ (θ - 1) := by
  have h1 : (w + 1) ^ (θ - 1) ≤ (2 * w) ^ (θ - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [mul_pow] at h1
  have h2 : (2 : ℝ) ^ (θ - 1) ≤ 2 ^ θ := pow_le_pow_right₀ (by norm_num) (Nat.sub_le θ 1)
  have h3 : 0 ≤ w ^ (θ - 1) := pow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

end ChaosF.BarrierProofs

module

public import ChaosF.Section3.Proofs.LnE2b

/-! # Part F, Section 3: the accelerations and the budget bounds of `LineAction` (prefix `e_`, file LnE1)

`e_acc`: the acceleration of a system is the sum of the pair forces in the form `F_ij n_ij` plus `f_i`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

/-- `coreForce` is the magnitude times the unit vector (its magnitude coefficient is nonnegative). -/
lemma e_coreForce_eq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    coreForce ζ ε x = ‖coreForce ζ ε x‖ • (‖x‖⁻¹ • x) := by
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hs : 0 ≤ ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε) :=
    mul_nonneg (Real.rpow_nonneg hε.le _) (la_pr_nonneg hζ (div_nonneg (norm_nonneg x) hε.le))
  have hnorm : ‖coreForce ζ ε x‖ = ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε) := by
    unfold coreForce
    rw [if_neg hx, norm_smul, hn, mul_one, Real.norm_of_nonneg hs]
  rw [hnorm]
  unfold coreForce
  rw [if_neg hx]

/-- The acceleration of a system as a sum of pair forces `F_ij n_ij` and the exterior force. -/
theorem e_acc {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N))
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (t : ℝ) (i : Fin N)
    (hdist : ∀ j ∈ A.erase i, (γ t i).1 ≠ (γ t j).1) :
    g_acc ζ ε A γ f t i = ∑ j ∈ A.erase i, pairF ζ ε (γ t) i j • (‖(γ t i).1 - (γ t j).1‖⁻¹ • ((γ t i).1 - (γ t j).1))
      + f t i := by
  unfold g_acc
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hx : (γ t i).1 - (γ t j).1 ≠ 0 := sub_ne_zero.2 (hdist j hj)
  have key := e_coreForce_eq hζ hε hx
  conv_lhs => rw [key]
  rw [smul_smul]
  rfl

end ChaosF.Proofs

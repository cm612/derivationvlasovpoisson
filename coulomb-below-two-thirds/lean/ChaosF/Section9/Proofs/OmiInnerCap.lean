module

public import ChaosF.Section9.Proofs.OmiInnerPair
public import ChaosF.Gen.EnvVel

/-! # Restoring the distances above the smaller omitted cutoff -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set

noncomputable def omi_inner_near {N : ℕ} (E : Env) (A : Finset (Fin N))
    (u : ℝ) (Z : Config N) : ℝ :=
  charge N * ∑ i ∈ A, ∑ j ∈ A.filter
    (fun j => i < j ∧ ‖(Z i).1 - (Z j).1‖ < dm N), pairS E.s (E.K N) u (Z i) (Z j)

theorem omi_inner_cap {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} (E : Env)
    (hE : E.Good pad Cf cf) {u : ℝ} (hu : u ∈ Icc 0 E.T)
    (A : Finset (Fin N)) (Z : Config N) :
    ‖omi_inner_near E A u Z - charge N * pairSum A (pairS E.s (E.K N) u) Z‖ ≤
      charge N * ((A.card:ℝ)^2 * (2 * Cf * (dm N ^ 2)⁻¹)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < dm N := by unfold dm scd powScale S3.sc; positivity
  have hC := hE.data.C_pos
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let M := 2 * Cf * (dm N ^ 2)⁻¹
  have hM : 0 ≤ M := by unfold M; positivity
  unfold omi_inner_near pairSum
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg hq,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hq
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((A.card:ℝ)*M) ?_).trans ?_
  · intro i _
    simp only [Finset.sum_filter,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ M ?_).trans (by rw [nsmul_eq_mul])
    intro j _
    by_cases hij : i < j
    · by_cases hnear : ‖(Z i).1 - (Z j).1‖ < dm N
      · simpa [hij,hnear] using hM
      · simpa [hij,hnear,Real.norm_eq_abs,M] using
          (omi_inner_pair hN E hE hu (Z i) (Z j) hd (le_of_not_gt hnear))
    · simpa [hij] using hM
  · rw [nsmul_eq_mul,← mul_assoc,← sq]

end ChaosF.Proofs

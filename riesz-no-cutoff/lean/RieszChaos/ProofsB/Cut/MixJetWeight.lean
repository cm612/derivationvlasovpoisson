module

public import RieszChaos.ProofsB.Cut.MixFlat
public import RieszChaos.ProofsB.Cut.MixJetWeightCore
public import RieszChaos.ProofsB.Zero.ZlgScore

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- Independent-shell score weights for any prescribed finite moment.
The same weight is used at the beginning and end of each characteristic. -/
theorem cut_mix_shell_weight (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (p : ℕ) :
    ∃ (W : ℕ → ℝ → Phase → ℝ) (A : ℝ), 0 ≤ A ∧
      (∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z,
        1 ≤ W N t z ∧ ‖D.a N t z‖ ≤ W N t z ∧
        D.F N t z * W N t z ^ p ≤ A*japaneseBracket z ^ (-(8:ℝ))) ∧
      (∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z z',
        ‖D.a N t z - D.a N t z'‖ ≤ ‖z-z'‖ * (W N t z ^ 2 + W N t z' ^ 2)) ∧
      (∀ N s t, s ∈ profileTimeInterval D.T → t ∈ profileTimeInterval D.T → ∀ z,
        W N t (D.flow.Φ t s z) = W N s z) := by
  let hf := cut_mix_flat D hm
  obtain ⟨G,hG,hF⟩ := cut_mix_canonical D hm
  have hpos (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : t ∈ profileTimeInterval D.T)
      (z : Phase) : 0 < D.F N t z := by
    rw [hF N t ht]
    have hη := cut_mix_rate_mem hN
    unfold zlgF
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (hη.2.trans (by norm_num))) (hf.nonnegative t ht z))
      (mul_pos hη.1 (zlgG_pos D.hα hf hG t z))
  apply cut_mix_shell_weight_of_score D hm hpos _ p
  intro lam hlam hlam'
  obtain ⟨B,hB,HB⟩ := zlg_score D.hα hf hG hlam hlam'
  refine ⟨B,hB,?_⟩
  intro N hN t ht
  simpa only [ha N,velocityScore,hF N t ht] using
    HB (cut_mix_rate N) (cut_mix_rate_mem hN) t ht

end RieszChaos.ProofsB

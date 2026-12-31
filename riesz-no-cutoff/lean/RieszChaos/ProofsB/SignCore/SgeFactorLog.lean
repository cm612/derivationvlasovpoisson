module

public import RieszChaos.ProofsB.SignCore.SgeFactorMix
public import RieszChaos.ProofsB.SignCore.SgeFactorPolynomial

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The density logarithm is smooth and its positive-order jets on the mark
set have arbitrarily small polynomial growth in the row size. -/
theorem sge_factor_trial_log (D : CutTrial) (J : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, (∀ z, 0 < D.F N t z) ∧
      ContDiff ℝ ∞ (D.F N t) ∧ ContDiff ℝ ∞ (fun z => Real.log (D.F N t z))) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval D.T, ∀ z, japaneseBracket z ≤ (N : ℝ)^δ →
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ‖iteratedFDeriv ℝ j (fun w => Real.log (D.F N t w)) z‖ ≤ C * (N : ℝ)^κ := by
  rcases D.regime with ⟨heq,hbase,hreg⟩ | ⟨hm,_⟩
  · have hpoly : UniformPolynomialLogDerivativeBounds D.T D.g := by
      rcases hreg with ⟨hstrong,_⟩ | ⟨_,hpoly,_⟩
      · exact hstrong.strong_log_derivatives.toPolynomial
      · exact hpoly
    obtain ⟨k,C,hC,hjet⟩ := sge_factor_poly_finite (T := D.T) J
      (fun j t z => ‖iteratedFDeriv ℝ (j+1) (fun w => Real.log (D.g t w)) z‖)
      (fun j => hpoly.bound (j+1) (Nat.succ_pos _))
    obtain ⟨δ,hδ,hscale⟩ := sge_factor_poly_margin k hκ
    refine ⟨fun N _ t ht => ?_, δ,hδ,C,hC,fun N hN t ht z hz j hj hjJ => ?_⟩
    · rw [heq N]
      exact ⟨hbase.positive t ht, hbase.schwartz.contDiff t ht, hbase.log_contDiff t ht⟩
    · rw [heq N]
      cases j with
      | zero => omega
      | succ j =>
        exact (hjet j (by omega) t ht z).trans
          (mul_le_mul_of_nonneg_left (hscale N hN z hz) hC)
  · obtain ⟨hsm,C,hC,hjet⟩ := sge_factor_mix_log D hm J hκ
    refine ⟨fun N hN t ht => ?_, 1,zero_lt_one,C,hC,fun N hN t ht z _ j hj hjJ => ?_⟩
    · obtain ⟨hp,hs⟩ := hsm N hN t ht
      exact ⟨hp, hs, hs.log (fun z => (hp z).ne')⟩
    · exact hjet N hN t ht z j hj hjJ

#print axioms sge_factor_trial_log

end RieszChaos.ProofsB

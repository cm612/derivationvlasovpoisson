module

public import RieszChaos.ProofsB.SignCore.SgeFactorMix
public import RieszChaos.ProofsB.SignCore.SgeFactorPolynomial
public import RieszChaos.ProofsB.SignCore.SgeFactorScore

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- A symbol row has smooth phase derivatives and polynomial bounds.
The phase exponent can be positive only for a base profile. -/
theorem sge_symbol_jets (D : CutTrial) (J : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ContDiff ℝ ∞ (D.a N t)) ∧
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ (K = 0 ∨ BaseProfile D.α D.T D.g) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z, ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j (D.a N t) z‖ ≤ C * (N : ℝ)^κ * japaneseBracket z ^ K := by
  let L := Proofs.rkTheta.comp Proofs.rkVelRestr
  rcases D.regime with ⟨_,hbase,hreg⟩ | ⟨hm,ha | ⟨_,ha⟩⟩
  · rcases hreg with ⟨hstrong,ha⟩ | ⟨_,_,a,ha,heq⟩
    · have hscore (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :=
        sge_factor_score (hbase.schwartz.contDiff t ht) (hbase.positive t ht)
      obtain ⟨B,hB,hlog⟩ := sge_factor_strong_log hstrong.strong_log_derivatives J
      refine ⟨fun N _ t ht => by rw [ha N]; exact (hscore t ht).1,
        0, ‖L‖*B, by positivity, Or.inl rfl, fun N hN t ht z j hj => ?_⟩
      rw [ha N, pow_zero, mul_one]
      apply ((hscore t ht).2 _ _).trans
      refine (mul_le_mul_of_nonneg_left (hlog j hj t ht z) (norm_nonneg L)).trans ?_
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hN) hκ.le)
    · obtain ⟨K,B,hB,hb⟩ := sge_factor_poly_finite J
        (fun j t z => ‖iteratedFDeriv ℝ j (a t) z‖) ha.bound
      refine ⟨fun N _ t ht => by rw [heq N]; exact ha.smooth t ht,
        K, B, hB, Or.inr hbase, fun N hN t ht z j hj => ?_⟩
      rw [heq N]
      exact (hb j hj t ht z).trans <| mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hB (Real.one_le_rpow (by exact_mod_cast hN) hκ.le))
        (pow_nonneg (Real.sqrt_nonneg _) _)
  · obtain ⟨hsm,B,hB,hlog⟩ := sge_factor_mix_log D hm (J+1) hκ
    have hscore (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :=
      sge_factor_score (hsm N hN t ht).2 (hsm N hN t ht).1
    refine ⟨fun N hN t ht => by rw [ha N]; exact (hscore N hN t ht).1,
      0, ‖L‖*B, by positivity, Or.inl rfl, fun N hN t ht z j hj => ?_⟩
    rw [ha N, pow_zero, mul_one, mul_assoc]
    exact ((hscore N hN t ht).2 j z).trans <|
      mul_le_mul_of_nonneg_left (hlog N hN t ht z (j+1) (by omega) (by omega)) (norm_nonneg L)
  · obtain ⟨C,hC,H⟩ := ha.jets J hκ
    refine ⟨fun N hN t ht => contDiff_infty.2 fun m => ?_,0,C,hC,Or.inl rfl,
      fun N hN t ht z j hj => ?_⟩
    · obtain ⟨_,_,h⟩ := ha.jets m one_pos
      exact (h N hN t ht).1
    · rw [pow_zero, mul_one]
      exact (H N hN t ht).2 j hj z

#print axioms sge_symbol_jets

end RieszChaos.ProofsB

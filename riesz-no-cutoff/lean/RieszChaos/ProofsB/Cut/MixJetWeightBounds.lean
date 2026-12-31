module

public import RieszChaos.ProofsB.Cut.DiscardMixtureBounds

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- The finite moments of the independent-shell weight have a uniform
spatial and velocity envelope once its exponent is chosen for the moment. -/
theorem cut_mix_weight_envelope (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hpos : ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z, 0 < D.F N t z)
    (p : ℕ) {lam C : ℝ} (hlam : 0 ≤ lam) (hp : (p:ℝ)*lam ≤ 1/2) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
      D.F N t z * (C*max 1 (D.F N t z ^ (-lam)))^p ≤ A*japaneseBracket z ^ (-(8:ℝ)) := by
  obtain ⟨B,hB,HB⟩ := cut_mix_density_bracket D hm 16
  refine ⟨C^p*(B+B^(1/2:ℝ)),by positivity,?_⟩
  intro N hN t ht z
  let f := D.F N t z
  let J := japaneseBracket z
  have hf : 0 < f := hpos N hN t ht z
  have hJ : 1 ≤ J := by
    unfold J japaneseBracket phaseNormSq
    apply Real.le_sqrt_of_sq_le
    norm_num
    positivity
  have hJ0 : 0 < J := by linarith
  have hF : f ≤ B*J^(-16:ℝ) := by
    simpa [f,J] using (HB N t ht z).2
  have hJpow : J^(-16:ℝ) ≤ J^(-8:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
  have hFhalf : f^(1/2:ℝ) ≤ B^(1/2:ℝ)*J^(-8:ℝ) := calc
    _ ≤ (B*J^(-16:ℝ))^(1/2:ℝ) := Real.rpow_le_rpow hf.le hF (by norm_num)
    _ = _ := by rw [Real.mul_rpow hB (by positivity), ←Real.rpow_mul hJ0.le]; norm_num
  have hbound : f*(max 1 (f ^ (-lam)))^p ≤ (B+B^(1/2:ℝ))*J^(-8:ℝ) := by
    by_cases hsmall : f ≤ 1
    · rw [max_eq_right (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hf hsmall (neg_nonpos.mpr hlam)),
        ← Real.rpow_natCast, ← Real.rpow_mul hf.le]
      have he : f * f ^ (-lam*(p:ℝ)) = f ^ (1-(p:ℝ)*lam) := by
        calc
          _ = f^((1:ℝ) + -lam*(p:ℝ)) := by rw [Real.rpow_add hf, Real.rpow_one]
          _ = _ := by congr 1; ring
      rw [he]
      exact (Real.rpow_le_rpow_of_exponent_ge hf hsmall (by linarith)).trans
        (hFhalf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    · have hf1 : 1 ≤ f := by linarith
      have hh : f^(-lam) ≤ 1 := by simpa using
        (Real.rpow_le_rpow_of_exponent_le hf1 (neg_nonpos.mpr hlam))
      rw [max_eq_left hh,one_pow,mul_one]
      exact hF.trans ((mul_le_mul_of_nonneg_left hJpow hB).trans
        (mul_le_mul_of_nonneg_right (by have := Real.rpow_nonneg hB (1/2:ℝ); linarith)
          (by positivity)))
  change f*(C*max 1 (f^(-lam)))^p ≤ C^p*(B+B^(1/2:ℝ))*J^(-8:ℝ)
  rw [mul_pow, ← mul_assoc, mul_comm f (C^p), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (pow_nonneg hC _)

end RieszChaos.ProofsB

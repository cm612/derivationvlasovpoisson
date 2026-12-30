module

public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.ColourSum

@[expose] public section

namespace RieszChaos.ProofsB

/-- The empirical field derivative splits into its ordered off-diagonal
pair sum and a single-particle diagonal term. -/
theorem varSup_field_algebra (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ)
    (g : Phase → Pos →L[ℝ] ℝ) (c : Phase → ℝ) {n : ℕ} (hn : 0 < n) (Z : Config n) :
    (n : ℝ)^(-(1/2 : ℝ)) * (∑ i, (c (Z i) + g (Z i)
      (RieszChaos.rieszAcceleration α Z i - rieszField α f s (position (Z i))))) =
      (n : ℝ)^(-(3/2 : ℝ)) *
        pairSumFin (fun x y => g x (linearisedForceKernel α f s x y) + c y) Z +
      (n : ℝ)^(-(3/2 : ℝ)) *
        (∑ i, (c (Z i) - g (Z i) (rieszField α f s (position (Z i))))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let K (i j : Fin n) := rieszKernel α (position (Z i) - position (Z j))
  let E (i : Fin n) := rieszField α f s (position (Z i))
  let H (x y : Phase) := g x (linearisedForceKernel α f s x y) + c y
  let F (i : Fin n) := g (Z i) (RieszChaos.rieszAcceleration α Z i - E i)
  have hforce (i : Fin n) : (∑ j, g (Z i) (K i j)) = (n : ℝ) * g (Z i) (RieszChaos.rieszAcceleration α Z i) := by
    have hk : (∑ j, K i j) = ∑ j ∈ Finset.univ.erase i, K i j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp [K, rieszKernel_zero]
    rw [← map_sum, hk, RieszChaos.rieszAcceleration]
    change g (Z i) (∑ j ∈ Finset.univ.erase i, K i j) =
      (n : ℝ) * g (Z i) ((n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, K i j)
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
  have hrow (i : Fin n) : (∑ j, H (Z i) (Z j)) = (n : ℝ) * F i + ∑ j, c (Z j) := by
    change (∑ j, (g (Z i) (K i j - E i) + c (Z j))) = _
    simp_rw [map_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hforce i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold F
    rw [map_sub]
    ring
  have hfull : (∑ i, ∑ j, H (Z i) (Z j)) = (n : ℝ) * ∑ i, (c (Z i) + F i) := by
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib]
    ring
  have hdiag : pairSumFin H Z + (∑ i, (c (Z i) - g (Z i) (E i))) =
      ∑ i, ∑ j, H (Z i) (Z j) := by
    have hself (i : Fin n) : H (Z i) (Z i) = c (Z i) - g (Z i) (E i) := by
      change g (Z i) (rieszKernel α (position (Z i) - position (Z i)) - E i) + c (Z i) = _
      rw [sub_self, rieszKernel_zero, zero_sub, map_neg]
      ring
    simp only [pairSumFin, ← hself]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hone : (∑ j : Fin n, if i = j then H (Z i) (Z j) else 0) = H (Z i) (Z i) := by simp
    rw [← hone, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases hij : i = j <;> simp [hij]
  have hpow : (n : ℝ)^(-(3/2 : ℝ)) * (n : ℝ) = (n : ℝ)^(-(1/2 : ℝ)) := by
    simpa only [show -(3/2 : ℝ) + 1 = -(1/2 : ℝ) by norm_num, Real.rpow_one] using
      (Real.rpow_add hnR (-(3/2 : ℝ)) 1).symm
  change (n : ℝ)^(-(1/2 : ℝ)) * (∑ i, (c (Z i) + F i)) =
    (n : ℝ)^(-(3/2 : ℝ)) * pairSumFin H Z +
      (n : ℝ)^(-(3/2 : ℝ)) * (∑ i, (c (Z i) - g (Z i) (E i)))
  rw [← mul_add, hdiag, hfull, ← mul_assoc, hpow]

end RieszChaos.ProofsB

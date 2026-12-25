module

public import ChaosF.Section6.Proofs.PairCapScales

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- The extra scale separations needed by the cutoff-free strip and
the suffix-coordinate estimates. -/
theorem signed_incr_absolute_scales :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2 ≤ N →
      scRf N ≤ scTau N ∧ 250/gz 2 N ≤ 1 ∧
      4*scRf N ≤ 2*scYf N ∧ 4*scRf N ≤ 2*scYv N ∧ 4*scRf N ≤ 2*scUv N ∧
      scYv N ≤ scUv N ∧ scRho N ≤ scRf N/2 := by
  obtain ⟨N₁,h₁⟩ := cap_small_power (63832*eta) (1/2) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₂,h₂⟩ := cap_small_power (186919*eta) (1/2) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₃,h₃⟩ := cap_small_power (220919*eta) (1/2) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₄,h₄⟩ := cap_small_power (2*(eta/50)) (1/250) (by norm_num [eta]) (by norm_num)
  refine ⟨max N₁ (max N₂ (max N₃ N₄)),?_⟩
  intro N hN hn
  have h₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have h₁' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow (a b : ℤ) (hab : a ≤ b) : powScale a N ≤ powScale b N :=
    Real.rpow_le_rpow_of_exponent_le h₁'
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by norm_num [eta]))
  have hratio (a b : ℤ) :
      powScale a N / powScale b N = (N:ℝ)^(-(((b-a : ℤ):ℝ)*eta)) := by
    unfold powScale
    rw [←Real.rpow_sub h₀]
    congr 1
    push_cast
    ring
  have pr (a b : ℤ) (hh : (N:ℝ)^(-(((b-a : ℤ):ℝ)*eta)) ≤ 1/2) :
      powScale a N ≤ powScale b N/2 := by
    have hp : 0 < powScale b N := Real.rpow_pos_of_pos h₀ _
    linarith [(div_le_iff₀ hp).mp ((hratio a b).trans_le hh)]
  have hRρ : scRho N ≤ scRf N/2 := pr (-565751) (-501919)
    (by convert h₁ N (by omega) using 1 <;> norm_num)
  have hRf : scRf N ≤ scYf N/2 := pr (-501919) (-315000)
    (by convert h₂ N (by omega) using 1 <;> norm_num)
  have hRv : scRf N ≤ scYv N/2 := pr (-501919) (-281000)
    (by convert h₃ N (by omega) using 1 <;> norm_num)
  have hVU : scYv N ≤ scUv N := hpow (-281000) (-10000) (by norm_num)
  have hΓ' := h₄ N (by omega)
  have hz : 0 < gz 2 N := Real.rpow_pos_of_pos h₀ _
  have hΓ : 250/gz 2 N ≤ 1 := by
    have he : (gz 2 N)⁻¹ = (N:ℝ)^(-(2*(eta/50))) := by
      unfold gz
      rw [←Real.rpow_neg h₀.le]
    rw [div_eq_mul_inv,he]
    linarith
  exact ⟨hpow (-501919) (-100194) (by norm_num),hΓ,by linarith,by linarith,by linarith,
    hVU,hRρ⟩

end ChaosF.S7

module

public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section9.LongDefs

/-! # Comparing the old and long scales in the exterior estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set

lemma lngA_ext_lengths (T : ℝ) (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      (N:ℝ) ^ (-10:ℝ) ≤ blockLen T N ∧ scBigH N / 2 ≤ blockLen T N ∧
      blockLen T N ≤ sc xT N := by
  obtain ⟨N₀,h₀⟩ := partition_lengths_proof T hT
  refine ⟨N₀,?_⟩
  intro N hn hN
  obtain ⟨_,_,_,hB,_⟩ := h₀ N hn
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₁ : (1 : ℝ) ≤ N := by linarith
  refine ⟨le_trans ?_ hB.1,hB.1,hB.2.trans ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (N:ℝ) ^ (-10:ℝ) * (N:ℝ) := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ = (N:ℝ) ^ ((-10:ℝ) + 1) := by rw [Real.rpow_add_one (by linarith : (N:ℝ) ≠ 0)]
      _ ≤ scBigH N := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  · exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta, xT])

end ChaosF.Proofs
